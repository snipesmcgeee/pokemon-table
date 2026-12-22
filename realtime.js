/* realtime.js — the Real-time battle style for exhibitions (prototype, Dec 21 2026).

   How it works, in two steps:
     1. RT.simulate(...)  works the whole battle out ahead of time and writes a RECORDING:
          where every Pokémon was four times a second, plus a list of events (attacks, misses, KOs).
     2. RT.play(...)      shows that recording, like a video: pause, speed, rewind, skip to the result.
   Nothing is decided while you watch, so a battle can be replayed and always comes out the same.

   Rules (Jack, Dec 21 2026): no hexes; 1 hex = 1 unit of distance; one attack timer per Pokémon, set by its Speed.
   Prototype limits: two computer teams, up to 6 each, open map, damage only (no walls, move shapes, statuses or abilities).

   index.html hands in the game's own rules (damage formula, speed table, crits), so they live in one place only. */
const RT = (() => {
  // ---- The dials: change these to tune how a battle feels ----
  const T = {
    tick: 0.05,          // the battle is worked out in steps of this many seconds
    every: 5,            // save positions every 5 steps (= 4 times a second)
    secPerOrder: 0.4,    // attack timer = Order × this (Order 14 → 5.6 s, Order 4 → 1.6 s)
    walkSlow: 0.7,       // walking speed of the slowest Pokémon, units a second…
    walkRange: 3,        // …and the fastest walks this many times faster
    stop: 0.5,           // seconds a Pokémon stands still when it attacks
    think: 0.25,         // how often a Pokémon rethinks its plan
    body: 0.55,          // half a Pokémon's width (they can't overlap)
    reach: 0.15,         // a little slack on every range, so touching counts as range 1
    limit: 300           // time limit in seconds
  };
  const LIMITS = { teams: 2, each: 6 };
  const timerFor = order => order * T.secPerOrder;
  const walkFor = order => T.walkSlow * Math.pow(T.walkRange, (14 - order) / 10);

  // Dice that always give the same rolls for the same seed
  function dice(seed) {
    let a = seed >>> 0;
    const next = () => { a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
    return n => 1 + Math.floor(next() * n);
  }

  /* ═══ 1. WORK THE BATTLE OUT ═══════════════════════════════════════
     input = { seed, w, h, teams: [{id, name, color}], units: [{unit, x, y, img, imgFallback, moves: [{mv, range, slow, hits}]}] }
     rules = { calcDamage, speedOf, tier, crit, multiHit, hitChance }   (from index.html)
     onProgress(share 0–1) runs now and then; return false from it to cancel (simulate then gives back null). */
  async function simulate(input, rules, onProgress) {
    const started = performance.now(), d = dice(input.seed), ev = [];
    const basic = { mv: { name: 'Basic hit', type: '???', category: 'Physical', power: 40, accuracy: null }, range: 1, slow: 1, hits: 1 };   // when nothing it knows can hurt the target
    const us = input.units.map((x, i) => {
      const order = rules.tier(rules.speedOf(x.unit)).order;
      return { i, u: x.unit, side: x.unit.side, x: x.x, y: x.y, hp: x.unit.maxHp, moves: x.moves, order, wait: timerFor(order), left: timerFor(order), walk: walkFor(order),
        still: 0, thinkAt: (i % 5) * T.tick, plan: null, dead: false, path: [], dealt: 0, kos: 0, cache: {} };
    });
    const gap = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
    // Average damage of a move on a target (worked out once per pair: nothing changes stats in this prototype)
    const expected = (a, b, m, k) => a.cache[b.i + '|' + k] ??= (() => {
      const hits = Array.isArray(m.hits) ? 3 : m.hits, dmg = rules.calcDamage({ b: null, att: a.u, def: b.u, move: m.mv, roll: 20, crit: false, spread: false }).damage * hits;
      return dmg * (rules.hitChance(m.mv, a.u, b.u) ?? 100) / 100;
    })();
    // Pick the foe and move that do the most damage for the time they take (walking there + the attack timer)
    const choose = a => {
      let best = null;
      for (const b of us) {
        if (b.dead || b.side === a.side) continue;
        let opts = a.moves.map((m, k) => ({ m, k, dmg: expected(a, b, m, k) })).filter(o => o.dmg > 0);
        if (!opts.length) opts = [{ m: basic, k: -1, dmg: expected(a, b, basic, -1) }];
        for (const o of opts) {
          const walk = Math.max(0, gap(a, b) - o.m.range) / a.walk, time = Math.max(a.left, walk) + a.wait * o.m.slow;
          let v = Math.min(o.dmg, b.hp) / time;
          if (o.dmg >= b.hp) v *= 1.3;                                  // finishing one off is worth more
          if (a.plan && a.plan.b === b) v *= 1.2;                       // don't keep changing targets
          if (!best || v > best.v) best = { v, b, m: o.m };
        }
      }
      return best;
    };
    const attack = (a, t) => {
      const { b, m } = a.plan, mv = m.mv, chance = rules.hitChance(mv, a.u, b.u);
      a.still = T.stop; a.wait = timerFor(a.order) * m.slow; a.left = a.wait;
      const e = { t: +t.toFixed(2), a: a.i, b: b.i, m: mv.name, y: mv.type, far: gap(a, b) > 1.6 ? 1 : 0, w: +a.wait.toFixed(2) };
      if (chance != null && d(100) > chance) { ev.push({ ...e, miss: 1 }); return; }
      const n = Array.isArray(m.hits) ? (m.hits[0] === 2 && m.hits[1] === 5 ? rules.multiHit(d(20)) : m.hits[0] + d(m.hits[1] - m.hits[0] + 1) - 1) : m.hits;
      let dmg = 0, crit = false, eff = 1;
      for (let h = 0; h < n && dmg < b.hp; h++) {
        const d6 = d(6), d12 = d(12), d20 = d(20), c = rules.crit(mv, d20), r = rules.calcDamage({ b: null, att: a.u, def: b.u, move: mv, roll: d6 + d12 + d20, crit: c, spread: false });
        dmg += r.damage; crit ||= c; eff = r.eff;
      }
      dmg = Math.min(dmg, b.hp); b.hp -= dmg; a.dealt += dmg;
      if (b.hp <= 0) { b.dead = true; a.kos++; e.ko = 1; }
      ev.push({ ...e, d: dmg, h: b.hp, ...(crit ? { c: 1 } : {}), ...(eff !== 1 ? { f: eff } : {}) });
    };
    const alive = side => us.some(x => !x.dead && x.side === side), sidesLeft = () => input.teams.filter(t => alive(t.id));
    let step = 0, t = 0, last = performance.now();
    for (; ; step++) {
      t = step * T.tick;
      if (step % T.every === 0) for (const a of us) if (!a.dead) a.path.push(Math.round(a.x * 50), Math.round(a.y * 50));
      if (sidesLeft().length < 2 || t >= T.limit) break;
      // Everyone acts in the order their timers run out (ties: raw speed, then a coin flip that changes every step)
      const turn = us.filter(a => !a.dead).sort((p, q) => p.left - q.left || q.u.stats.spe - p.u.stats.spe || ((p.i + step) % 2) - ((q.i + step) % 2));
      for (const a of turn) {
        if (a.dead) continue;
        a.left = Math.max(0, a.left - T.tick);
        if (a.still > 0) { a.still -= T.tick; continue; }
        if (!a.plan || a.plan.b.dead || t >= a.thinkAt) { a.plan = choose(a); a.thinkAt = t + T.think; }
        if (!a.plan) continue;
        const b = a.plan.b, g = gap(a, b);
        if (g <= a.plan.m.range + T.reach) { if (a.left <= 0) attack(a, t); continue; }
        let dx = (b.x - a.x) / (g || 1), dy = (b.y - a.y) / (g || 1);
        // Someone in the way: lean to one side to go around them
        for (const o of us) { if (o === a || o === b || o.dead) continue; const ox = o.x - a.x, oy = o.y - a.y, og = Math.hypot(ox, oy) || 1e-6; if (og < T.body * 2 + .3 && (ox * dx + oy * dy) / og > .5) { const s = ox * dy - oy * dx > 0 ? 1 : -1; const px = -dy, py = dx; dx += px * s * .9; dy += py * s * .9; } }
        const l = Math.hypot(dx, dy) || 1, go = Math.min(a.walk * T.tick, g - a.plan.m.range);
        a.x += dx / l * go; a.y += dy / l * go;
      }
      // Nobody overlaps, nobody leaves the map
      for (let i = 0; i < us.length; i++) { const p = us[i]; if (p.dead) continue;
        for (let j = i + 1; j < us.length; j++) { const q = us[j]; if (q.dead) continue;
          let ox = q.x - p.x, oy = q.y - p.y, og = Math.hypot(ox, oy); if (og >= T.body * 2) continue;
          if (og < 1e-6) { ox = 1; oy = 0; og = 1; }
          const push = (T.body * 2 - Math.min(og, T.body * 2)) / 2; p.x -= ox / og * push; p.y -= oy / og * push; q.x += ox / og * push; q.y += oy / og * push; } }
      for (const a of us) { a.x = Math.max(T.body, Math.min(input.w - T.body, a.x)); a.y = Math.max(T.body, Math.min(input.h - T.body, a.y)); }
      if (performance.now() - last > 40) {   // let the page breathe: update the progress bar, notice a Cancel
        const lost = 1 - Math.min(...input.teams.map(tm => { const mine = us.filter(x => x.side === tm.id); return mine.reduce((s, x) => s + x.hp, 0) / mine.reduce((s, x) => s + x.u.maxHp, 0); }));
        if (onProgress?.(Math.max(lost, t / T.limit)) === false) return null;
        await new Promise(r => setTimeout(r)); last = performance.now();
      }
    }
    // Who won: the last team standing; at the time limit, most KOs, then the bigger share of HP left
    const left = sidesLeft(), score = input.teams.map(tm => { const mine = us.filter(x => x.side === tm.id); return { id: tm.id, kos: mine.reduce((s, x) => s + x.kos, 0), hp: mine.reduce((s, x) => s + x.hp, 0) / mine.reduce((s, x) => s + x.u.maxHp, 0) }; });
    const top = [...score].sort((p, q) => q.kos - p.kos || q.hp - p.hp), draw = top[0].kos === top[1].kos && top[0].hp === top[1].hp;
    return { v: 1, seed: input.seed, w: input.w, h: input.h, dt: T.tick * T.every, dur: +t.toFixed(2), ms: Math.round(performance.now() - started),
      winner: left.length === 1 ? left[0].id : draw ? null : top[0].id, why: left.length === 1 ? 'last' : 'time', teams: input.teams, ev,
      units: us.map((a, i) => ({ side: a.side, name: a.u.name, lv: a.u.level, hp: a.u.maxHp, w: +timerFor(a.order).toFixed(2), img: input.units[i].img, img2: input.units[i].imgFallback, dealt: a.dealt, kos: a.kos, path: a.path })) };
  }

  /* ═══ 2. WATCH IT ══════════════════════════════════════════════════
     play(el, rec, { esc, onEnd, seen })  draws the recording into el. onEnd() runs the first time the result is shown. */
  const COLOR = { Normal: '#9a9a80', Fire: '#f08030', Water: '#5b8df0', Grass: '#5fb548', Electric: '#e8bd1a', Ice: '#6fc7c7', Fighting: '#c03028', Poison: '#a040a0', Ground: '#cfae55', Flying: '#9484e0', Psychic: '#f85888', Bug: '#98a820', Rock: '#b09a38', Ghost: '#705898', Dragon: '#7038f8', Dark: '#705848', Steel: '#9a9ab8', Fairy: '#e288a0' };
  const SPEEDS = [0.5, 1, 2, 4];
  const clock = s => Math.floor(s / 60) + ':' + String(Math.floor(s % 60)).padStart(2, '0');
  function play(el, rec, { esc, onEnd, seen }) {
    const NS = 'http://www.w3.org/2000/svg', mk = (tag, at, into) => { const n = document.createElementNS(NS, tag); for (const k in at) n.setAttribute(k, at[k]); into?.appendChild(n); return n; };
    const teamOf = Object.fromEntries(rec.teams.map(t => [t.id, t]));
    let t = seen ? rec.dur : 0, playing = !seen, rate = 1, follow = true, shown = -1, last = 0, cam = null, ended = false;
    el.innerHTML = `<div class="rt">
      <div class="card rt-stage"><svg class="rt-map" preserveAspectRatio="xMidYMid meet"></svg><div class="rt-end" hidden></div></div>
      <div class="card stack rt-ctl">
        <div class="row"><span class="rt-time"></span><input type="range" class="rt-bar" min="0" max="${rec.dur}" step="0.05" aria-label="Battle time"></div>
        <div class="row"><button class="btn small primary" data-pp></button><button class="btn small" data-back>↺ 5 s</button>
          <div class="seg">${SPEEDS.map(s => `<button data-rate="${s}">${s}×</button>`).join('')}</div>
          <button class="btn small" data-cam></button><div class="spacer"></div><button class="btn small ghost" data-skip>Skip to result</button></div>
      </div>
      <div class="two rt-teams">${rec.teams.map(tm => `<div class="card"><div class="row" style="margin-bottom:8px"><span class="sw" style="background:${esc(tm.color)}"></span><b>${esc(tm.name)}</b><div class="spacer"></div><span class="muted" data-left="${esc(tm.id)}"></span></div>
        ${rec.units.map((u, i) => u.side !== tm.id ? '' : `<div class="rt-row" data-u="${i}"><span>${esc(u.name)} <span class="muted">Lv ${u.lv}</span></span><span class="muted" data-hp></span><div class="rt-hp"><i></i></div></div>`).join('')}</div>`).join('')}</div>
      <div class="card"><h2>What happened</h2><div class="rt-log"></div></div></div>`;
    const $ = s => el.querySelector(s), svg = $('.rt-map'), bar = $('.rt-bar');
    // The ground: faint lines one unit apart, so distances can be read
    const defs = mk('defs', {}, svg), pat = mk('pattern', { id: 'rtgrid', width: 1, height: 1, patternUnits: 'userSpaceOnUse' }, defs);
    mk('path', { d: 'M1 0H0V1', class: 'rt-line' }, pat);
    mk('rect', { width: rec.w, height: rec.h, class: 'rt-ground' }, svg); mk('rect', { width: rec.w, height: rec.h, fill: 'url(#rtgrid)' }, svg);
    const tokens = mk('g', {}, svg), bars = mk('g', {}, svg), fx = mk('g', {}, svg);
    const R = .47, ring = 2 * Math.PI * (R + .07);
    const toks = rec.units.map(u => {
      const g = mk('g', { class: 'rt-tok' }, tokens), color = teamOf[u.side].color;
      mk('circle', { r: R, class: 'rt-disc', style: `stroke:${color}` }, g);
      const timer = mk('circle', { r: R + .07, class: 'rt-timer', 'stroke-dasharray': ring, transform: 'rotate(-90)' }, g);
      const im = mk('image', { href: u.img || '', x: -.56, y: -.6, width: 1.12, height: 1.12 }, g); im.addEventListener('error', () => { if (u.img2 && im.getAttribute('href') !== u.img2) im.setAttribute('href', u.img2); });
      const top = mk('g', {}, bars);   // HP bars are drawn above every token, so a crowd can't hide them
      mk('rect', { x: -.5, y: -.74, width: 1, height: .13, rx: .06, class: 'rt-hpbg' }, top);
      const hp = mk('rect', { x: -.5, y: -.74, width: 1, height: .13, rx: .06 }, top);
      return { g, top, hp, timer };
    });
    const at = (u, time) => { const p = u.path, n = p.length / 2, f = Math.min(n - 1, time / rec.dt), i = Math.floor(f), j = Math.min(n - 1, i + 1), k = f - i; return [(p[i * 2] + (p[j * 2] - p[i * 2]) * k) / 50, (p[i * 2 + 1] + (p[j * 2 + 1] - p[i * 2 + 1]) * k) / 50]; };
    // Everything at one moment, worked out from the events up to it (so rewinding is just showing an earlier moment)
    const stateAt = time => {
      const s = rec.units.map(u => ({ hp: u.hp, died: null, lastAt: 0, wait: u.w })); let n = 0;
      for (const e of rec.ev) { if (e.t > time) break; n++; const a = s[e.a]; a.lastAt = e.t; a.wait = e.w; a.act = e; if (!e.miss) { s[e.b].hp = e.h; if (e.ko) s[e.b].died = e.t; } }
      return { s, n };
    };
    const line = e => { const A = rec.units[e.a], B = rec.units[e.b], nm = u => `<b style="border-bottom:2px solid ${esc(teamOf[u.side].color)}">${esc(u.name)}</b>`;
      return `<div><span class="muted">${clock(e.t)}</span> ${nm(A)} used ${esc(e.m)} on ${nm(B)}: ${e.miss ? 'missed' : `${e.d} damage${e.c ? ', critical hit' : ''}${e.f === 0 ? ', no effect' : e.f > 1 ? ', super effective' : e.f < 1 ? ', not very effective' : ''}`}${e.ko ? ` — <b>${esc(B.name)} is knocked out!</b>` : ''}</div>`; };
    const draw = dtReal => {
      const { s, n } = stateAt(t), pos = rec.units.map(u => at(u, t));
      rec.units.forEach((u, i) => {
        const k = toks[i], st = s[i], gone = st.died != null ? Math.min(1, (t - st.died) / .6) : 0; let [x, y] = pos[i];
        if (st.act && !st.act.far && t - st.act.t < .3) { const [bx, by] = at(rec.units[st.act.b], st.act.t), l = Math.hypot(bx - x, by - y) || 1, q = Math.sin((t - st.act.t) / .3 * Math.PI) * .4; x += (bx - x) / l * q; y += (by - y) / l * q; }   // close attacks: a quick lunge
        k.g.style.display = gone >= 1 ? 'none' : ''; k.g.style.opacity = 1 - gone; k.g.setAttribute('transform', `translate(${x.toFixed(3)} ${y.toFixed(3)}) scale(${(1 - gone * .5).toFixed(2)})`);
        k.top.style.display = st.hp > 0 ? '' : 'none'; k.top.setAttribute('transform', `translate(${x.toFixed(3)} ${y.toFixed(3)})`);
        const f = st.hp / u.hp; k.hp.setAttribute('width', Math.max(0, f)); k.hp.setAttribute('class', f > .5 ? 'rt-good' : f > .2 ? 'rt-mid' : 'rt-low');
        k.timer.setAttribute('stroke-dashoffset', ring * (1 - Math.min(1, (t - st.lastAt) / st.wait)));
      });
      // Effects of the last second: shots flying, damage numbers floating up
      let h = '';
      for (let i = n - 1; i >= 0 && t - rec.ev[i].t < 1; i--) { const e = rec.ev[i], age = t - e.t, [ax, ay] = at(rec.units[e.a], e.t), [bx, by] = at(rec.units[e.b], e.t), c = COLOR[e.y] || '#888';
        if (e.far && age < .3) { const q = age / .3; h += `<line x1="${ax}" y1="${ay}" x2="${ax + (bx - ax) * q}" y2="${ay + (by - ay) * q}" stroke="${c}" stroke-width=".12" stroke-linecap="round" opacity=".55"/><circle cx="${ax + (bx - ax) * q}" cy="${ay + (by - ay) * q}" r=".2" fill="${c}"/>`; }
        if (age > (e.far ? .25 : .1)) { if (!e.miss && age < .5) h += `<circle cx="${bx}" cy="${by}" r="${.4 + age}" fill="none" stroke="${c}" stroke-width=".1" opacity="${1 - age * 2}"/>`;
          h += `<text x="${bx}" y="${by - .95 - age * .6}" class="rt-num${e.c ? ' big' : ''}" opacity="${Math.min(1, 2 - age * 2)}">${e.miss ? 'Miss' : e.f === 0 ? 'No effect' : e.d + (e.c ? '!' : '')}</text>`; } }
      fx.innerHTML = h;
      // Camera: follow the ones still standing, or show the whole map
      const live = pos.filter((_, i) => s[i].died == null || t - s[i].died < .6), box = svg.getBoundingClientRect(), shape = (box.width / box.height) || 1.4;
      let want = [0, 0, rec.w, rec.h];
      if (follow && live.length) { const xs = live.map(p => p[0]), ys = live.map(p => p[1]), x0 = Math.min(...xs) - 1.6, x1 = Math.max(...xs) + 1.6, y0 = Math.min(...ys) - 1.8, y1 = Math.max(...ys) + 1.6;
        let w = Math.max(8, x1 - x0), hh = Math.max(6, y1 - y0); if (w / hh < shape) w = hh * shape; else hh = w / shape; want = [(x0 + x1 - w) / 2, (y0 + y1 - hh) / 2, w, hh]; }
      cam = cam && dtReal != null ? cam.map((v, i) => v + (want[i] - v) * Math.min(1, dtReal * 3)) : want;
      svg.setAttribute('viewBox', cam.map(v => v.toFixed(3)).join(' '));
      $('.rt-time').textContent = clock(t) + ' / ' + clock(rec.dur); if (document.activeElement !== bar || playing) bar.value = t;
      if (n !== shown) { shown = n;
        el.querySelectorAll('[data-u]').forEach(r => { const i = +r.dataset.u, f = s[i].hp / rec.units[i].hp; r.classList.toggle('out', s[i].hp <= 0); r.querySelector('[data-hp]').textContent = s[i].hp > 0 ? `${s[i].hp}/${rec.units[i].hp}` : 'KO'; const b = r.querySelector('i'); b.style.width = f * 100 + '%'; b.className = f > .5 ? 'good' : f > .2 ? 'mid' : 'low'; });
        rec.teams.forEach(tm => { const mine = rec.units.map((u, i) => [u, s[i]]).filter(([u]) => u.side === tm.id); el.querySelector(`[data-left="${CSS.escape(tm.id)}"]`).textContent = `${mine.filter(([, x]) => x.hp > 0).length} of ${mine.length} left`; });
        $('.rt-log').innerHTML = rec.ev.slice(Math.max(0, n - 30), n).reverse().map(line).join('') || '<span class="muted">Nobody has attacked yet.</span>'; }
      const over = t >= rec.dur, end = $('.rt-end');
      if (over && end.hidden) { const w = teamOf[rec.winner], mvp = [...rec.units].sort((p, q) => q.kos - p.kos || q.dealt - p.dealt)[0];
        end.innerHTML = `<b style="font-size:1.4rem">${w ? `${esc(w.name)} wins!` : 'Draw.'}</b><span>${rec.why === 'time' ? 'Time ran out (most KOs, then HP left). ' : ''}Top Pokémon: ${esc(mvp.name)}, ${mvp.kos} KO${mvp.kos === 1 ? '' : 's'} and ${mvp.dealt} damage.</span>`; }
      end.hidden = !over; if (over) { playing = false; if (!ended) { ended = true; if (!seen) onEnd?.(); } }
      $('[data-pp]').textContent = over ? '↺ Watch again' : playing ? '⏸ Pause' : '▶ Play';
    };
    const buttons = () => { el.querySelectorAll('[data-rate]').forEach(b => b.setAttribute('aria-pressed', +b.dataset.rate === rate)); $('[data-cam]').textContent = follow ? 'Whole map' : 'Follow the action'; };
    const seek = v => { t = Math.max(0, Math.min(rec.dur, v)); draw(); };
    $('[data-pp]').onclick = () => { if (t >= rec.dur) { t = 0; playing = true; } else playing = !playing; draw(); };
    $('[data-back]').onclick = () => seek(t - 5);
    $('[data-skip]').onclick = () => seek(rec.dur);
    $('[data-cam]').onclick = () => { follow = !follow; buttons(); draw(0); };
    el.querySelectorAll('[data-rate]').forEach(b => b.onclick = () => { rate = +b.dataset.rate; buttons(); });
    bar.oninput = () => { playing = false; seek(+bar.value); };
    const frame = now => { if (!svg.isConnected) return; const dt = Math.min(.1, (now - (last || now)) / 1000); last = now; if (playing) t = Math.min(rec.dur, t + dt * rate); if (playing || dt) draw(dt); requestAnimationFrame(frame); };
    buttons(); draw(); requestAnimationFrame(frame);
  }
  return { simulate, play, LIMITS, dials: T };
})();
