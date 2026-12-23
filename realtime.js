/* realtime.js — the Real-time battle style for exhibitions (prototype, Dec 21 2026).

   How it works, in two steps:
     1. RT.simulate(...)  works the whole battle out ahead of time and writes a RECORDING:
          where every Pokémon was four times a second, plus a list of events (attacks, misses, KOs).
     2. RT.play(...)      shows that recording, like a video: pause, speed, rewind, skip to the result.
   Nothing is decided while you watch, so a battle can be replayed and always comes out the same.

   Rules (Jack, Dec 21 2026): no hexes; 1 hex = 1 unit of distance; one attack timer per Pokémon, set by its Speed.
   What a move, status or ability DOES comes from the hex game's own code in index.html, so there is one set of rules.
   Computer teams only: any number of teams, up to LIMITS.total Pokémon in all. */
const RT = (() => {
  // ---- The dials: change these to tune how a battle feels ----
  const T = {
    tick: 0.05,          // the battle is worked out in steps of this many seconds
    every: 5,            // save positions every 5 steps (= 4 times a second)
    secPerOrder: 0.4,    // attack timer = Order × this (Order 14 → 5.6 s, Order 4 → 1.6 s); Orders here can be in between, like 9.6
    walkSlow: 0.7,       // walking speed of the slowest Pokémon, units a second…
    walkRange: 3,        // …and the fastest walks this many times faster
    stop: 0.5,           // seconds a Pokémon stands still when it attacks
    think: 0.5,         // how often a Pokémon rethinks its plan
    body: 0.55,          // half a Pokémon's width (they can't overlap)
    reach: 0.15,         // a little slack on every range, so touching counts as range 1
    wall: 0.82,          // how close a Pokémon's middle can get to the middle of a wall (small enough to fit through a one-hex gap)
    sight: 0.45,         // how wide a wall is when checking for a clear view
    patience: 0.8,       // seconds a full attack timer waits for its planned target before hitting whoever it can reach instead
    detour: 0.9,         // stuck in one spot this many seconds while walking? it looks for a way around whoever is in the way
    giveUp: 1.5,         // no closer to its target after this many seconds with a full timer? it looks for someone else…
    giveUpFor: 3,        // …and leaves that one alone for this long
    healAt: 0.5,         // Smart: heals at or below this share of its HP
    keepAway: 2.2,       // Smart: a ranged Pokémon backs off from foes closer than this while its timer refills…
    backOff: 1.5,        // …but only this many units per turn, and at 70% speed, so it can always be caught
    setUp: 0.25,         // Smart: how often it takes a safe chance to raise its stats
    limit: 300           // time limit in seconds, when the setup doesn't give one
  };
  const VERSION = 3;   // goes up when recordings change shape
  const LIMITS = { total: 150 };   // about 30 s to work out on a computer; saving would allow more
  const timerFor = order => order * T.secPerOrder;
  const walkFor = order => T.walkSlow * Math.pow(T.walkRange, (14 - order) / 10);

  /* ═══ 1. WORK THE BATTLE OUT ═══════════════════════════════════════
     input = { id, b (a battle built by the hex game, everyone placed), cols, rows, w, h }
     G     = the hex game's own functions (see rtGame in index.html). This file only decides WHERE Pokémon walk, WHEN they act and
             WHAT they pick; the hex game's code works out what a move, status or ability does.
     Each Pokémon also always stands "on" the hex nearest to it, because that code thinks in hexes (knockback, hazards, auras).
     One full attack timer = one turn. onProgress(share) runs now and then; return false to cancel (gives back null). */
  const d = n => 1 + Math.floor(Math.random() * n);
  const roll = async (_, dice) => { const values = dice.map(d); return { values, total: values.reduce((a, x) => a + x, 0) }; };
  async function simulate(input, G, onProgress) {
    const started = performance.now(), b = input.b, mis = { cells: b.grid.cells, blocked: b.grid.blocked || [], hazards: [] }, ev = [], env = () => ({ b, mis, roll, auto: true, lines: [], keepTurn: false });
    b.exactSpeed = true;   // every point of Speed counts here (hex battles use the Speed table's steps); see exactOrder in index.html
    let t = 0, gv = 0, gsig = '', errs = 0, kosNow = []; const limit = input.limit || T.limit, atHex = {}, at = k => atHex[k] ??= G.at(k); mis.teamStarts = input.teamStarts || {};
    const us = Object.values(b.units).map((u, i) => { const [x, y] = at(u.pos || Object.values(b.units).find(o => o.side === u.side && o.pos).pos), [img, img2] = G.art(u); return { i, sv: 0, sig: '', backed: 0, id: u.id, side: u.side, x, y, hex: u.pos || null, enter: !u.pos, armed: false, still: 0, thinkAt: 0, plan: null, pick: null, path: [], dealt: 0, est: {}, seen: { hp: u.hp, tag: '', name: u.name }, first: { name: u.name, lv: u.level, hp: u.maxHp, img, img2 } }; });
    const U = a => b.units[a.id], who = id => us.find(a => a.id === id), on = a => G.onField(b, U(a)), gap = (p, q) => Math.hypot(p.x - q.x, p.y - q.y);
    // The hex nearest a spot (the map is a rectangle of hexes; odd rows sit half a hex to the right)
    const hexAt = (x, y) => { let best = null; const r0 = (y - .6) * Math.sqrt(3) / 1.5; for (const r1 of [Math.floor(r0), Math.ceil(r0)]) { const r = Math.max(0, Math.min(input.rows - 1, r1)), c = Math.max(0, Math.min(input.cols - 1, Math.round(x - .5 - (r & 1) / 2))), k = (c - (r - (r & 1)) / 2) + ',' + r, [hx, hy] = at(k), g = Math.hypot(hx - x, hy - y); if (!best || g < best.g) best = { g, k }; } return best.k; };
    // ---- Walls (Jack's hex rules: you walk around them; ranged moves need a clear view; area moves go through) ----
    const wallSet = new Set(mis.blocked), walls = mis.blocked.map(at), open = mis.cells.filter(k => !wallSet.has(k)), fields = {};
    // Is the straight line between two spots at least `room` away from the middle of every wall?
    const clear = (x1, y1, x2, y2, room, what = walls) => { const dx = x2 - x1, dy = y2 - y1, len = dx * dx + dy * dy || 1e-9; for (const [x, y] of what) { const k = Math.max(0, Math.min(1, ((x - x1) * dx + (y - y1) * dy) / len)); if ((x1 + dx * k - x) ** 2 + (y1 + dy * k - y) ** 2 < room * room) return false; } return true; };
    // A clear view: from any part of one Pokémon to the same part of the other (middle, or either side)
    const sees = (p, q) => { if (!walls.length) return true; const g = gap(p, q) || 1, ox = -(q.y - p.y) / g * .4, oy = (q.x - p.x) / g * .4; return [0, 1, -1].some(k => clear(p.x + ox * k, p.y + oy * k, q.x + ox * k, q.y + oy * k, T.sight)); };
    const needsView = mv => !!mv && G.shapeOf(mv).kind === 'range';
    const straight = (a, c) => clear(a.x, a.y, c.x, c.y, T.wall - .02);
    let kept = 0; const stepsTo = hex => { if (!fields[hex]) { if (++kept > 300) { for (const k in fields) delete fields[k]; kept = 1; } fields[hex] = G.stepsFrom(mis, hex); } return fields[hex]; };         // steps from every hex to this one, around walls
    const walkDist = (a, c) => !walls.length || straight(a, c) ? gap(a, c) : Math.max(gap(a, c), stepsTo(c.hex).get(a.hex) ?? 999);
    // Smart Pokémon walk around hazard tiles that would hurt them, unless the detour is more than about 3 steps
    const smart = a => (input.style?.[a.side] ?? input.aiStyle ?? 'smart') !== 'simple';
    const badTiles = a => !smart(a) || !b.hazards?.length ? [] : b.hazards.filter(h => h.side !== a.side && (h.kind === 'rocks' || G.grounded(b, U(a)))).map(h => h.hex);
    const NEXT = [[1, 0], [1, -1], [0, -1], [-1, 0], [-1, 1], [0, 1]], beside = k => { const [q, r] = k.split(',').map(Number); return NEXT.map(([dq, dr]) => (q + dq) + ',' + (r + dr)); }, openSet = new Set(open);
    const careful = (hex, bad) => {   // like stepsTo, but stepping on a bad tile counts as 4 steps
      const dist = new Map([[hex, 0]]), cost = new Set(bad), rows = [[hex]];
      for (let s = 0; s < rows.length; s++) for (const k of rows[s] || []) { if (dist.get(k) !== s) continue; const c = s + (cost.has(k) ? 4 : 1); for (const n of beside(k)) if (openSet.has(n) && c < (dist.get(n) ?? Infinity)) { dist.set(n, c); (rows[c] ??= []).push(n); } }
      return dist;
    };
    // Where to head: straight at the target, or the farthest point along the shortest way around that can be walked to directly
    const heading = (a, c) => {
      const bad = badTiles(a).filter(k => k !== c.hex && k !== a.hex), spots = bad.map(at);
      const safe = (x, y) => clear(a.x, a.y, x, y, T.wall - .02) && (!spots.length || clear(a.x, a.y, x, y, .6, spots));
      if (safe(c.x, c.y)) return [c.x, c.y];
      const key = a.hex + '>' + c.hex + '|' + bad.join(' '); if (a.way?.key === key) return a.way.to;
      const f = bad.length ? careful(c.hex, bad) : stepsTo(c.hex); let k = a.hex, to = null;
      for (let i = 0; i < 40 && f.get(k) > 0; i++) { const next = beside(k).filter(n => f.get(n) < f.get(k)).sort((p, q) => f.get(p) - f.get(q))[0]; if (!next) break; const p = at(next); if (to && !safe(p[0], p[1])) break; to = p; k = next; }
      a.way = { key, to: to || [c.x, c.y] }; return a.way.to;
    };
    // Blocked by other Pokémon: the shortest way around them (and walls) to a free spot in reach of the target. null = every way is blocked.
    const around = (a, c, range, view) => {
      const others = us.filter(o => o !== a && on(o)), bad = new Set(badTiles(a));
      const free = k => { const [x, y] = at(k); return others.every(o => Math.hypot(o.x - x, o.y - y) >= .85); };
      for (const avoid of bad.size ? [bad, new Set()] : [bad]) {   // around hazards too, if there is such a way
        const from = new Map([[a.hex, null]]), q = [a.hex];
        for (let i = 0; i < q.length; i++) {
          const [x, y] = at(q[i]);
          if (i && Math.hypot(c.x - x, c.y - y) <= range + .3 && (!view || sees({ x, y }, c))) { const way = []; for (let k = q[i]; k !== a.hex; k = from.get(k)) way.unshift(at(k)); return way; }
          for (const n of beside(q[i])) if (!from.has(n) && openSet.has(n) && !avoid.has(n) && free(n)) { from.set(n, q[i]); q.push(n); }
        }
      }
      return null;
    };
    // Speed only changes when the Pokémon or the field does, so it's remembered until then
    const pace = a => { const k = a.sv + '|' + gv; if (a.pace?.k !== k) a.pace = { k, order: G.tierOf(U(a), b).order, speed: G.currentSpeed(U(a), b) }; return a.pace; };
    const tier = a => pace(a).order;
    const AURAS = new Set(['Air Lock', 'Cloud Nine', 'Neutralizing Gas', 'Dark Aura', 'Fairy Aura', 'Aura Break', 'Sword of Ruin', 'Tablets of Ruin', 'Vessel of Ruin', 'Beads of Ruin', 'Flower Gift', 'Friend Guard', 'Battery', 'Power Spot', 'Steely Spirit', 'Plus', 'Minus', 'Damp']);   // abilities that change other Pokémon's damage
    // Note which Pokémon changed (HP, stats, statuses…) or whether the field did: damage estimates are only redone for those
    const mark = () => {
      for (const a of us) { const u = U(a), s = JSON.stringify([u.name, u.hp, u.status, u.stages, u.v, u.ab, u.types, u.stats, u.item, u.moves]); if (s !== a.sig) { a.sig = s; a.sv++; } }
      const g = JSON.stringify([b.weather?.kind, b.terrain?.kind, (b.timers || []).map(x => [x.k, x.side]), us.filter(a => on(a) && AURAS.has(U(a).ab?.now || U(a).ability)).map(a => a.i)]); if (g !== gsig) { gsig = g; gv++; }
    };
    const tagOf = u => u.fainted ? '' : [u.inside ? 'INSIDE' : '', u.status ? u.status.toUpperCase() : '', ...G.boardTags(u)].filter(Boolean).join(' ');
    let field = '', haz = '', lifeSig = '', koSig = '';
    const livesNow = () => b.lives?.mode === 'team' ? { ...b.teamLives } : b.lives?.mode === 'pokemon' ? us.map(a => U(a).lives || 0) : null;

    // Run a piece of the hex game's code, tidy up what it leaves open, and record what changed
    async function happen(info, fn) {
      const n0 = G.logCount(b); let res; kosNow = [];
      try { res = await fn(); for (let i = 0; i < 400 && settle(); i++); } catch (e) { errs++; console.error('Real-time battle', info.m || '', e); }
      mark();
      const n = Math.min(200, G.logCount(b) - n0), l = n > 0 ? b.log.slice(-n).map(x => x.replace(/⟦[^⟧]*⟧(— )?/g, '')) : [], hp = [], st = [], nm = [];
      for (const a of us) { const u = U(a), tag = tagOf(u);
        if (u.name !== a.seen.name || u.maxHp !== (a.seen.max ?? a.first.hp)) { nm.push([a.i, u.name, u.maxHp, ...G.art(u)]); a.seen.name = u.name; a.seen.max = u.maxHp; }
        if (u.hp !== a.seen.hp) { hp.push([a.i, u.hp]); if (info.a != null && us[info.a].side !== a.side && u.hp < a.seen.hp) us[info.a].dealt += a.seen.hp - u.hp; a.seen.hp = u.hp; }
        if (tag !== a.seen.tag) { st.push([a.i, tag]); a.seen.tag = tag; } }
      for (const [i, , , was] of kosNow) if (info.a != null && us[info.a].side !== us[i].side) us[info.a].dealt += was;
      const e = { t: +t.toFixed(2), ...info, ...(kosNow.length ? { ko: kosNow.map(k => k.slice(0, 3)) } : {}), ...(l.length ? { l } : {}), ...(hp.length ? { hp } : {}), ...(st.length ? { st } : {}), ...(nm.length ? { nm } : {}) };
      const f = [G.fieldText(b), G.timersText(b)].filter(Boolean).join(' · '); if (f !== field) { field = f; e.f = f; }
      const hz = (b.hazards || []).map(h => [...at(h.hex).map(v => +v.toFixed(2)), h.kind, h.side]), hs = JSON.stringify(hz); if (hs !== haz) { haz = hs; e.hz = hz; }
      const lv = livesNow(), ls = JSON.stringify(lv); if (lv && ls !== lifeSig) { lifeSig = ls; e.lv = lv; }
      const ks = JSON.stringify(b.teamKOs || {}); if (ks !== koSig) { koSig = ks; e.tk = { ...b.teamKOs }; }
      if (Object.keys(e).length > 1) ev.push(e);
      return res;
    }
    // Anything a move left waiting for a trainer's tap is settled here. True = something changed, look again.
    function settle() {
      for (const a of us) { const u = U(a);
        if (!u.pos && a.hex) {   // it left the field: fainted, switched out, went inside Dondozo, or used a life
          if (u.out && !u.fainted && !u.inside) kosNow.push([a.i, +a.x.toFixed(2), +a.y.toFixed(2), a.seen.hp]);   // a life: knocked out here, about to come back
          a.hex = null; a.enter = true; a.armed = false; a.plan = a.pick = a.ready = a.way2 = a.prog = null; }
        else if (u.pos && u.pos !== a.hex) { [a.x, a.y] = at(u.pos); a.hex = u.pos; a.plan = a.way2 = a.prog = null; if (a.enter) { a.enter = false; a.armed = false; a.pick = null; a.backed = 0; a.still = .6; } } }   // pushed, leaped, swapped or just sent in
      if (b.over) return false;
      if (b.choices?.length) { const o = G.choiceOptions(b, b.choices[0]); if (o.length) G.resolveChoice(b, 0, o[0].key); else b.choices.shift(); return true; }
      // Empty places are filled from the bench (after a faint, or when a revived Pokémon has room)
      for (const tm of b.teams) { const mine = us.filter(a => a.side === tm.id).map(U), bench = mine.filter(u => !u.out && !u.fainted), room = (input.quota?.[tm.id] ?? mine.length) - mine.filter(u => u.out && !u.fainted).length;
        const asked = (b.needs || []).filter(n => n.side === tm.id), want = Math.min(room, bench.length);
        if (asked.length < want) b.needs = [...(b.needs || []), { side: tm.id, owner: bench[0].owner }];
        else if (asked.length > want) b.needs = b.needs.filter(n => n !== asked.at(-1)); }
      return b.started ? G.aiHousekeeping(b, mis) : false;   // the hex game's own computer: next in the team builder's order, into its team's starting area
    }

    // ---- Picking what to do ----
    const reachOf = mv => { const sh = G.shapeOf(mv); return ['line', 'range', 'aoe'].includes(sh.kind) ? Math.max(1, sh.n || 1) : 0; };
    const est = (a, c, mv) => { let m = a.est[c.i]; if (!m || m.a !== a.sv || m.c !== c.sv || m.g !== gv) m = a.est[c.i] = { a: a.sv, c: c.sv, g: gv, v: {} }; return m.v[mv.name] ??= G.estDamage(b, U(a), U(c), mv); };
    const hitsAllies = (a, mv) => { const sh = G.shapeOf(mv); return sh.kind === 'aoe' && !sh.foes && us.some(c => c !== a && c.side === a.side && on(c) && gap(a, c) <= sh.n + T.reach); };
    const foesOf = a => us.filter(c => on(c) && G.isEnemy(b, U(a), U(c)));
    // In a big battle only the nearest ones are worth weighing up (plus whoever it's already after)
    const nearFoes = (a, n) => { const fs = foesOf(a); if (fs.length <= n) return fs; const near = fs.sort((p, q) => gap(a, p) - gap(a, q)).slice(0, n), c = a.plan?.c; return c && on(c) && !near.includes(c) ? [...near, c] : near; };
    // How dangerous a Pokémon is: the share of a foe's HP its best attack takes, per second (averaged over its foes)
    const threat = c => { if (c.thr && c.thr.s === c.sv && c.thr.g === gv && t < c.thr.t) return c.thr.v; const fs = nearFoes(c, 6), ms = G.movesOf(U(c), b).filter(m => m.category !== 'Status');
      const v = fs.length ? fs.reduce((s, o) => s + Math.min(1, Math.max(0, ...ms.map(m => est(c, o, m))) / U(o).hp), 0) / fs.length / timerFor(tier(c)) : 0; c.thr = { s: c.sv, g: gv, t: t + 1, v: v + .02 }; return c.thr.v; };
    // Smart: what a move is worth fired from a spot = the share of remaining HP it takes from every foe it reaches, times how dangerous
    // that foe is (so the team finishes off weakened, dangerous foes first), minus the same for teammates (they count a bit more)
    const worth = (a, c, mv, x, y) => {
      const sh = G.shapeOf(mv), cap = o => Math.min(1, est(a, o, mv) / U(o).hp) * threat(o), kill = o => est(a, o, mv) >= U(o).hp ? 1.3 : 1;
      if (sh.kind !== 'aoe') { let v = cap(c) * kill(c); if (sh.kind === 'range' && sh.count > 1) for (const o of foesOf(a).filter(o => o !== c && Math.hypot(o.x - x, o.y - y) <= sh.n).slice(0, sh.count - 1)) v += cap(o) * kill(o); return v; }
      let v = 0; for (const o of us) { if (o === a || !on(o)) continue; const inside = Math.hypot(o.x - x, o.y - y) <= sh.n + T.reach; if (o === c || (inside && G.isEnemy(b, U(a), U(o)))) v += cap(o) * kill(o); else if (inside && !sh.foes) v -= cap(o) * 1.3 * kill(o); }
      return v;
    };
    // Self-KO moves: only when nearly down, or when they take out at least two foes. Never as the last one standing.
    const lastStand = (a, mv) => { if (!G.selfKO.has(mv.name)) return 1; if (us.filter(o => on(o) && o.side === a.side).length < 2) return .02;
      const u = U(a), n = G.shapeOf(mv).n || 1, kills = foesOf(a).filter(o => gap(a, o) <= n + T.reach && est(a, o, mv) >= U(o).hp).length; return u.hp <= u.maxHp * .3 || kills >= 2 ? 1 : .02; };
    // The most damage one foe nearby could do to it with its next attack
    const danger = a => Math.max(0, ...nearFoes(a, 8).filter(o => gap(a, o) <= 7).map(o => Math.max(0, ...G.movesOf(U(o), b).filter(m => m.category !== 'Status' && gap(a, o) <= reachOf(m) + 2).map(m => est(o, a, m)))));
    // Who to go for, and with which attack: the most damage for the time it takes (walking there + the attack timer)
    const choose = G.aiThinking(a => {
      const u = U(a), usable = G.movesOf(u, b), order = tier(a), walk = walkFor(order), left = a.armed ? 0 : timerFor(Math.max(0, order - u.meter)); let best = null;
      for (const c of nearFoes(a, 10)) for (const mv of usable) {
        if (mv.category === 'Status' || G.isSelfMove(mv)) continue;
        const dmg = est(a, c, mv); if (!(dmg > 0)) continue;
        const range = reachOf(mv), hp = U(c).hp; let v = Math.min(dmg, hp) / (Math.max(left, Math.max(0, walkDist(a, c) - (needsView(mv) && !sees(a, c) ? 1 : range)) / walk) + timerFor(order));
        if (dmg >= hp) v *= 1.3;                      // finishing one off is worth more
        if (a.plan?.c === c) v *= 1.2;                // don't keep changing targets
        if (smart(a)) {
          const close = Math.max(0, gap(a, c) - range), g = gap(a, c) || 1, w = worth(a, c, mv, a.x + (c.x - a.x) / g * close, a.y + (c.y - a.y) / g * close);
          if (w <= 0) continue;
          v = w / (Math.max(left, Math.max(0, walkDist(a, c) - (needsView(mv) && !sees(a, c) ? 1 : range)) / walk) + timerFor(order)) * lastStand(a, mv) * (a.plan?.c === c ? 1.2 : 1);
          if (G.hidden(U(c))) v *= .2; else if (U(c).v?.protect) v *= .4;      // up in the air, underground, or protecting itself
          if (a.avoid?.name === mv.name && t < a.avoid.until) v *= .05;
        } else if (hitsAllies(a, mv)) v *= .3;
        if (a.ready != null && t - a.ready >= T.patience) v /= 1 + Math.max(0, walkDist(a, c) - range) / walk;   // timer full for a while: the closer the better
        if (a.skip?.c === c && t < a.skip.until) v *= .1;   // couldn't get to this one: try someone else first
        if (!best || v > best.v) best = { v, c, mv, range };
      }
      if (best) return best;
      const c = foesOf(a).sort((p, q) => gap(a, p) - gap(a, q))[0]; return c ? { v: 0, c, mv: null, range: 1 } : null;   // nothing it has does damage: close in anyway
    });
    // The timer is full: which move this turn? The planned attack, or a status move the hex game's computer scoring likes
    const pickMove = G.aiThinking(a => {
      const u = U(a), usable = G.movesOf(u, b), c = a.plan.c, x = U(c), rnd = Math.random; let best = null;
      for (const mv of usable) {
        let s;
        if (mv === a.plan.mv) s = 100 + (est(a, c, mv) >= x.hp ? 4 : 0);
        else if (mv.category !== 'Status') s = est(a, c, mv) > 0 ? 98 : mv.power ? 90 : 97;
        else {
          s = G.aiScore(b, u, mv, x, usable, rnd).s; const hit = a.plan.mv ? est(a, c, a.plan.mv) / x.hp : 0; if (s === 100) s = rnd() < (smart(a) && hit > .3 ? .08 : .35) ? 100 : 97.5;   // "might be useful": now and then
          if (mv.name === 'Stealth Rock' && G.rocksFull(b, u)) s -= 40;
          if (u.v?.lastMove === mv.name) s -= 4;
          if (G.alreadyHas(b, mv, G.isSelfMove(mv) ? u : x)) s -= 10;
          if (G.moveAuto(mv).auto === 'no') s -= 20;
          if (smart(a)) {
            const share = u.hp / u.maxHp, up = Object.entries(mv.fx?.user || {}).filter(([, n]) => n > 0);
            if (G.selfKO.has(mv.name)) s = share <= .25 && rnd() < .5 ? 100.5 : 80;                             // Memento, Healing Wish
            else if (G.heals(mv)) s = share <= T.healAt && u.v?.lastMove !== mv.name && danger(a) < G.healSize(b, u, mv) * .9 && hit < 1 ? 103 : share < .7 ? 97 : 80;   // heal when hurt (not if the next hit undoes it, or it can finish its target), never twice in a row
            else if (up.length && G.isSelfMove(mv)) {                                                            // set up only when the next hit wouldn't hurt much
              const high = Math.max(...up.map(([k]) => u.stages?.[k] || 0)), left = u.hp - danger(a);
              s = high < 2 && share >= .6 && left > u.maxHp * .4 && hit < .6 ? (rnd() < T.setUp ? 101 : 97) : 85;
            }
          }
        }
        if (mv.name === 'Perish Song') {   // the singer goes down too, so only when it takes more foes with it than teammates (itself included)
          const heard = us.filter(o => o !== a && on(o) && U(o).v?.perish == null && gap(a, o) <= reachOf(mv) + T.reach), foes = heard.filter(o => o.side !== a.side).length;
          s = foes > heard.length - foes + 1 || (foes && u.hp <= u.maxHp * .3) ? 100.5 : 0; }
        if (smart(a)) { if (mv !== a.plan.mv && mv.category !== 'Status' && (worth(a, c, mv, a.x, a.y) <= 0 || lastStand(a, mv) < 1)) s -= 30; }
        else if (hitsAllies(a, mv)) s -= 30;
        s += rnd() * .1; if (!best || s > best.s) best = { s, mv };
      }
      return best && { mv: best.mv, c, at: t };
    });
    // It has waited long enough: the best attack that hits someone from right where it stands (null = nobody in reach)
    const reachNow = G.aiThinking(a => {
      const u = U(a); let best = null;
      for (const c of nearFoes(a, 10)) for (const mv of G.movesOf(u, b)) {
        if (mv.category === 'Status' || G.isSelfMove(mv) || gap(a, c) > reachOf(mv) + T.reach || (needsView(mv) && !sees(a, c))) continue;
        const dmg = est(a, c, mv); if (!(dmg > 0) || lastStand(a, mv) < 1) continue;
        let v = smart(a) ? worth(a, c, mv, a.x, a.y) : Math.min(dmg, U(c).hp) * (hitsAllies(a, mv) ? .3 : 1); if (v <= 0) continue;
        if (G.hidden(U(c))) v *= .2; else if (U(c).v?.protect) v *= .4;
        if (!best || v > best.v) best = { v, c, mv };
      }
      return best;
    });
    const targetsFor = (a, mv, c) => {
      if (G.isSelfMove(mv)) return [];
      const sh = G.shapeOf(mv), near = us.filter(o => o !== a && on(o) && gap(a, o) <= reachOf(mv) + T.reach && (!needsView(mv) || sees(a, o))).sort((p, q) => gap(a, p) - gap(a, q));
      if (sh.kind === 'aoe') return near.filter(o => !sh.foes || o.side !== a.side).map(o => o.id);
      const rd = G.redirectFor({ ...b, noMap: true }, mis, U(a), mv), pull = rd && near.find(o => o.id === rd.id);   // Follow Me, Lightning Rod…
      if (pull) return [pull.id];
      const first = near.includes(c) ? [c] : [], n = sh.kind === 'range' ? sh.count || 1 : 1;
      return [...first, ...near.filter(o => o !== c && o.side !== a.side)].slice(0, n).map(o => o.id);
    };

    // ---- Turns ----
    const endTurn = async a => {
      let extra = false; await happen({}, () => { b.turn ??= { id: a.id, step: 'act' }; extra = G.endTurnWork(b); });
      if (extra && b.turn && !b.over) { const x = who(b.turn.id), mv = G.getMove(b.turn.forced); if (x && mv && on(x)) await useMove(x, mv, null); }   // Instruct
      b.turn = null; a.armed = false; a.pick = a.ready = null; a.backed = 0; if (!U(a).fainted) U(a).meter = 0;
    };
    const useMove = async (a, mv, c) => {
      const ids = targetsFor(a, mv, c), c0 = ids.length ? who(ids[0]) : null;
      await happen({ a: a.i, m: mv.name, y: mv.type, ...(ids.length ? { b: ids.map(id => who(id).i) } : {}), ...(c0 && gap(a, c0) > 1.6 ? { far: 1 } : {}) }, () => G.runMove(env(), U(a), mv, ids, {}));
      a.still = T.stop;
    };

    b.log = []; delete b.logN; mark();
    await happen({}, () => { for (let i = 0; i < 2000 && G.aiHousekeeping(b, mis); i++); G.beginBattle(b); });
    let last = performance.now(), step = 0;
    for (; ; step++) {
      t = step * T.tick;
      if (step % T.every === 0) for (const a of us) { const u = U(a); a.path.push(Math.round(a.x * 50), Math.round(a.y * 50), !on(a) ? -1 : Math.round(20 * Math.min(1, u.meter / tier(a)))); }
      if (b.over) break;
      if (t >= limit) {   // time: most KOs, then the bigger share of HP left
        const r = G.exAlive(b).map(sd => ({ sd, s: G.exScore(b, sd) })).sort((p, q) => q.s[0] - p.s[0] || q.s[1] - p.s[1]), tie = r.length > 1 && r[0].s[0] === r[1].s[0] && Math.abs(r[0].s[1] - r[1].s[1]) < 1e-9;
        await happen({}, () => { G.blog(b, 'Time ran out!'); G.exEnd(b, tie ? null : r[0].sd, 'time'); }); break;
      }
      for (const a of us.filter(on).sort((p, q) => pace(q).speed - pace(p).speed || Math.random() - .5)) {
        if (b.over) break; if (!on(a)) continue;
        const u = U(a), order = tier(a);
        if (a.armed && u.meter < order - .001 && u.meter === 0) { a.armed = false; a.pick = a.ready = null; }   // flinched: its timer was emptied
        if (!a.armed) u.meter = Math.min(order, u.meter + T.tick / T.secPerOrder);
        if (a.still > 0) { a.still -= T.tick; continue; }
        if (!a.armed && u.meter >= order - 1e-6) {   // the timer is full: its turn starts
          b.turnsTaken = (b.turnsTaken || 0) + 1; u.turnsN = (u.turnsN || 0) + 1; b.turn = { id: a.id, step: 'act' };
          const can = await happen({}, () => G.turnStart(b, u, roll));
          if (b.over) break;
          if (!on(a) || !can) { if (!u.fainted) await endTurn(a); b.turn = null; a.still = .2; continue; }
          a.armed = true; a.armedAt = t; if (a.ready == null) { a.ready = t; a.near = null; } a.pick = null; a.plan = null; a.sleepAct = b.turn?.sleepAct; b.turn = null;
        }
        if (!a.plan || !on(a.plan.c) || t >= a.thinkAt) { a.plan = choose(a); a.thinkAt = t + T.think; }
        if (!a.plan) continue;
        if (a.armed) {
          b.turn = { id: a.id, step: 'act', ...(a.sleepAct ? { sleepAct: true } : {}) };
          if (!a.pick || !on(a.pick.c) || t - a.pick.at > 1.5) a.pick = pickMove(a);
          const p = a.pick;
          if (p && smart(a) && G.shapeOf(p.mv).kind === 'aoe' && p.mv.category !== 'Status' && t - a.armedAt < timerFor(order) && gap(a, p.c) <= reachOf(p.mv) + T.reach && worth(a, p.c, p.mv, a.x, a.y) <= 0) {   // it would hurt its own team more: rethink
            a.avoid = { name: p.mv.name, until: t + 1.5 }; a.pick = null; a.plan = null; a.thinkAt = 0; b.turn = null; continue; }
          if (p && (G.isSelfMove(p.mv) || gap(a, p.c) <= reachOf(p.mv) + T.reach && (!needsView(p.mv) || sees(a, p.c)))) { u.meter = 0; await useMove(a, p.mv, p.c); if (!b.over) await endTurn(a); b.turn = null; continue; }
          if (t - a.ready >= T.patience && t >= (a.lookAt || 0)) {   // full for a while and still can't reach its target: hit whoever it can
            const q = reachNow(a); if (q) { u.meter = 0; await useMove(a, q.mv, q.c); if (!b.over) await endTurn(a); b.turn = null; a.plan = null; continue; }
            a.lookAt = t + .2; }
          b.turn = null;
          const wd = walkDist(a, a.plan.c);   // getting any closer? (blocked by a crowd, or chasing someone who keeps backing off)
          if (!a.near || a.near.c !== a.plan.c || wd < a.near.d - .5) a.near = { c: a.plan.c, d: wd, t };
          else if (a.way2) a.near.t = t;   // on its way around: give it a chance
          else if (t - a.near.t > T.giveUp) { a.skip = { c: a.plan.c, until: t + T.giveUpFor }; a.near = null; a.plan = a.pick = null; a.thinkAt = 0; continue; }
          if (t - a.armedAt > timerFor(order)) { const since = a.ready; await endTurn(a); if (!U(a).fainted) { U(a).meter = order; a.ready = since; } continue; }   // still chasing after a whole timer: that counts as a turn (burn hurts…), but it keeps its attack ready
        }
        if (['slp', 'frz'].includes(u.status)) continue;
        // Smart ranged Pokémon give ground while their timer refills
        if (!a.armed && smart(a) && a.plan.mv && a.plan.range >= 3 && (a.backed || 0) < T.backOff && !u.v?.bound) {
          const near = foesOf(a).filter(o => gap(a, o) < T.keepAway);
          if (near.length) { let ox = 0, oy = 0; for (const o of near) { const g = gap(a, o) || 1; ox += (a.x - o.x) / g / g; oy += (a.y - o.y) / g / g; }
            const l = Math.hypot(ox, oy) || 1, go = walkFor(order) * .7 * T.tick, nx = a.x + ox / l * go, ny = a.y + oy / l * go, k = hexAt(nx, ny);
            if (l > .05 && gap({ x: nx, y: ny }, a.plan.c) <= a.plan.range && (!needsView(a.plan.mv) || sees({ x: nx, y: ny }, a.plan.c)) && !badTiles(a).includes(k)) { a.x = nx; a.y = ny; a.backed = (a.backed || 0) + go; }
            continue; }
        }
        const goal = a.pick || a.plan, c = goal.c, range = (goal.mv && reachOf(goal.mv)) || 1, g = gap(a, c);
        const seen = !needsView(goal.mv) || sees(a, c); if (g <= range + T.reach * .5 && seen) { a.way2 = a.prog = null; continue; }
        if (t >= (a.checkAt || 0)) { const was = a.was; a.lean = was && Math.hypot(was[0] - a.x, was[1] - a.y) < .1 ? (Math.random() < .5 ? -1 : 1) : 0; a.was = [a.x, a.y]; a.checkAt = t + .6; }   // stuck behind someone? sidestep
        // Walking but not getting anywhere? Go around whoever is in the way, or pick someone else if there is no way around
        const pace1 = walkFor(order) * (u.v?.bound ? .25 : 1);
        if (!a.prog || Math.hypot(a.x - a.prog.x, a.y - a.prog.y) > .5) a.prog = { x: a.x, y: a.y, t };
        if (a.way2 && (a.way2.c !== c || !a.way2.to.length)) a.way2 = null;
        if (t - a.prog.t > T.detour / Math.min(1, pace1)) {
          const to = around(a, c, range, needsView(goal.mv)); a.prog = { x: a.x, y: a.y, t }; a.way2 = to ? { c, to } : null;
          if (!to) { a.skip = { c, until: t + T.giveUpFor }; a.plan = a.pick = null; a.thinkAt = 0; }
        }
        if (a.way2) { const w = a.way2.to; while (w.length && Math.hypot(w[0][0] - a.x, w[0][1] - a.y) < .3) w.shift(); }
        const wayOut = a.way2?.to[0]; if (wayOut) a.lean = 0;
        const [hx, hy] = wayOut || heading(a, c), hg = Math.hypot(hx - a.x, hy - a.y) || 1; let dx = (hx - a.x) / hg, dy = (hy - a.y) / hg;
        if (a.lean) [dx, dy] = [dx * .4 - dy * a.lean, dy * .4 + dx * a.lean];
        // Someone in the way: lean to one side to go around them
        if (!wayOut) for (const o of us) { if (o === a || o === c || !on(o)) continue; const ox = o.x - a.x, oy = o.y - a.y, og = Math.hypot(ox, oy) || 1e-6; if (og < T.body * 2 + .3 && (ox * dx + oy * dy) / og > .5) { const s = ox * dy - oy * dx > 0 ? 1 : -1, px = -dy, py = dx; dx += px * s * .9; dy += py * s * .9; } }
        const l = Math.hypot(dx, dy) || 1, go = Math.min(walkFor(order) * (u.v?.bound ? .25 : 1) * T.tick, wayOut ? hg : seen && g > range ? g - range : 9);
        a.x += dx / l * go; a.y += dy / l * go;
      }
      // Nobody overlaps, nobody leaves the map
      const live = us.filter(on);
      for (let i = 0; i < live.length; i++) for (let j = i + 1; j < live.length; j++) { const p = live[i], q = live[j]; let ox = q.x - p.x, oy = q.y - p.y, og = Math.hypot(ox, oy); if (og >= T.body * 2) continue;
        if (og < 1e-6) { ox = 1; oy = 0; og = 1e-6; }
        const push = (T.body * 2 - og) / 2, k = Math.hypot(ox, oy); p.x -= ox / k * push; p.y -= oy / k * push; q.x += ox / k * push; q.y += oy / k * push; }
      for (const a of live) {
        for (const [x, y] of walls) { const ox = a.x - x, oy = a.y - y; if (Math.abs(ox) >= T.wall || Math.abs(oy) >= T.wall) continue; const og = Math.hypot(ox, oy); if (og < T.wall && og > 1e-6) { a.x = x + ox / og * T.wall; a.y = y + oy / og * T.wall; } }
        a.x = Math.max(T.body, Math.min(input.w - T.body, a.x)); a.y = Math.max(T.body, Math.min(input.h - T.body, a.y));
        const k = hexAt(a.x, a.y); if (k === a.hex || wallSet.has(k) || b.over) continue;
        a.hex = U(a).pos = k; if (b.hazards?.some(h => h.hex === k && h.side !== a.side)) await happen({}, () => G.triggerTiles(b, U(a), [k]));   // walked onto a hazard
      }
      if (performance.now() - last > 40) {   // let the page breathe: update the progress bar, notice a Cancel
        const down = us.reduce((s, a) => s + (U(a).fainted ? 1 : 0), 0) / us.length, goal = b.ends?.kos ? Math.max(0, ...Object.values(b.teamKOs || {})) / b.ends.kos : 0;
        if (onProgress?.(Math.min(.98, Math.max(down, goal, t / limit))) === false) return null;
        await new Promise(r => setTimeout(r)); last = performance.now();
      }
    }
    return { v: VERSION, seed: input.id, w: input.w, h: input.h, walls: mis.blocked.map(k => at(k).map(v => +v.toFixed(2))), dt: T.tick * T.every, dur: +t.toFixed(2), ms: Math.round(performance.now() - started), ...(errs ? { errs } : {}),
      winner: b.winner || null, why: b.endReason || 'last', ends: { kos: b.ends?.kos || 0 }, outs: (b.outOrder || []).map(o => o.side), teams: b.teams.map(({ id, name, color }) => ({ id, name, color, place: b.placing?.[id] || 0, kos: b.teamKOs?.[id] || 0 })), ev,
      units: us.map(a => ({ side: a.side, ...a.first, dealt: a.dealt, kos: U(a).kos || 0, path: a.path })) };
  }

  /* Saving: a recording is squeezed (steps instead of positions, then gzip) so even big battles fit in one saved record.
     pack → { head, z }: head is the little bit the exhibitions list needs, z the rest as text. unpack puts it back together. */
  const steps = (p, sign) => { const out = [...p]; if (sign > 0) for (let i = 3; i < out.length; i++) { if (i % 3 !== 2) out[i] += out[i - 3]; } else for (let i = out.length - 1; i >= 3; i--) if (i % 3 !== 2) out[i] -= out[i - 3]; return out; };
  async function pack(rec) {
    const { ev, units, walls, ...head } = rec, text = JSON.stringify({ ev, walls, units: units.map(u => ({ ...u, path: steps(u.path, -1) })) });
    if (typeof CompressionStream === 'undefined') return { head, z: 'j' + text };   // an old browser: save it as it is
    const bytes = new Uint8Array(await new Response(new Blob([text]).stream().pipeThrough(new CompressionStream('gzip'))).arrayBuffer());
    let s = ''; for (let i = 0; i < bytes.length; i += 8192) s += String.fromCharCode(...bytes.subarray(i, i + 8192));
    return { head, z: 'g' + btoa(s) };
  }
  async function unpack(head, z) {
    let text = z.slice(1);
    if (z[0] === 'g') { if (typeof DecompressionStream === 'undefined') throw new Error('this browser is too old to play it'); text = await new Response(new Blob([Uint8Array.from(atob(text), c => c.charCodeAt(0))]).stream().pipeThrough(new DecompressionStream('gzip'))).text(); }
    const o = JSON.parse(text); o.units.forEach(u => { u.path = steps(u.path, 1); }); return { ...head, ...o };
  }

  /* ═══ 2. WATCH IT ══════════════════════════════════════════════════
     play(el, rec, { esc, onEnd, seen })  draws the recording into el. onEnd() runs the first time the result is shown. */
  const COLOR = { Normal: '#9a9a80', Fire: '#f08030', Water: '#5b8df0', Grass: '#5fb548', Electric: '#e8bd1a', Ice: '#6fc7c7', Fighting: '#c03028', Poison: '#a040a0', Ground: '#cfae55', Flying: '#9484e0', Psychic: '#f85888', Bug: '#98a820', Rock: '#b09a38', Ghost: '#705898', Dragon: '#7038f8', Dark: '#705848', Steel: '#9a9ab8', Fairy: '#e288a0' };
  // The scoreboard strip (hex exhibitions use it too): one small box per team — Pokémon left, KOs, shared lives, and a bar for the team's HP
  const scoreboard = (teams, esc) => `<div class="sbar">${teams.map(x => `<div class="${x.left ? '' : 'out'}" style="--c:${esc(x.color)}"><div class="l"><span class="sw" style="background:${esc(x.color)};width:10px;height:10px;border-radius:3px"></span><b>${esc(x.name)}</b><span title="Pokémon left">${x.left}/${x.of}</span><span title="KOs">⚔${x.kos}</span>${x.lives != null ? `<span title="Lives left">♥${x.lives}</span>` : ''}</div><div class="h"><i style="width:${(x.hp * 100).toFixed(1)}%"></i></div></div>`).join('')}</div>`;
  const SPEEDS = [0.5, 1, 2, 4];
  const clock = s => Math.floor(s / 60) + ':' + String(Math.floor(s % 60)).padStart(2, '0');
  function play(el, rec, { esc, onEnd, seen }) {
    const NS = 'http://www.w3.org/2000/svg', mk = (tag, at, into) => { const n = document.createElementNS(NS, tag); for (const k in at) n.setAttribute(k, at[k]); into?.appendChild(n); return n; };
    const teamOf = Object.fromEntries(rec.teams.map(t => [t.id, t]));
    let t = seen ? rec.dur : 0, playing = !seen, rate = 1, follow = true, shown = -1, last = 0, cam = null, ended = false;
    el.innerHTML = `<div class="rt">
      <div class="card rt-stage"><div data-score></div><div style="position:relative"><svg class="rt-map" preserveAspectRatio="xMidYMid meet"></svg><span class="pill rt-field" hidden></span></div><div class="rt-end" hidden></div></div>
      <div class="card stack rt-ctl">
        <div class="row"><span class="rt-time"></span><input type="range" class="rt-bar" min="0" max="${rec.dur}" step="0.05" aria-label="Battle time"></div>
        <div class="row"><button class="btn small primary" data-pp></button><button class="btn small" data-back>↺ 5 s</button>
          <div class="seg">${SPEEDS.map(s => `<button data-rate="${s}">${s}×</button>`).join('')}</div>
          <button class="btn small" data-cam></button><div class="spacer"></div><button class="btn small ghost" data-skip>Skip to result</button></div>
      </div>
      <div class="two rt-teams">${rec.teams.map(tm => `<div class="card"><div class="row" style="margin-bottom:8px"><span class="sw" style="background:${esc(tm.color)}"></span><b>${esc(tm.name)}</b><div class="spacer"></div><span class="muted" data-left="${esc(tm.id)}"></span></div>
        ${rec.units.map((u, i) => u.side !== tm.id ? '' : `<div class="rt-row" data-u="${i}"><span><span data-nm>${esc(u.name)}</span> <span class="muted">Lv ${u.lv}</span><span data-tags></span></span><span class="muted" data-hp></span><div class="rt-hp"><i></i></div></div>`).join('')}</div>`).join('')}</div>
      <div class="card"><h2>What happened</h2><div class="rt-log"></div></div></div>`;
    const $ = s => el.querySelector(s), svg = $('.rt-map'), bar = $('.rt-bar');
    // The ground: faint lines one unit apart, so distances can be read
    const defs = mk('defs', {}, svg), pat = mk('pattern', { id: 'rtgrid', width: 1, height: 1, patternUnits: 'userSpaceOnUse' }, defs);
    mk('path', { d: 'M1 0H0V1', class: 'rt-line' }, pat);
    mk('rect', { width: rec.w, height: rec.h, class: 'rt-ground' }, svg); mk('rect', { width: rec.w, height: rec.h, fill: 'url(#rtgrid)' }, svg);
    // Walls: round rocks, joined up where they touch
    const wg = mk('g', { class: 'rt-wall' }, svg), W = rec.walls || [];
    W.forEach(([x, y], i) => { mk('path', { d: `M${x} ${y}h.001` }, wg); for (const [x2, y2] of W.slice(i + 1)) if (Math.hypot(x2 - x, y2 - y) < 1.05) mk('path', { d: `M${x} ${y}L${x2} ${y2}` }, wg); });
    const tiles = mk('g', {}, svg), tokens = mk('g', {}, svg), bars = mk('g', {}, svg), fx = mk('g', {}, svg);
    const R = .47, ring = 2 * Math.PI * (R + .07);
    const toks = rec.units.map(u => {
      const g = mk('g', { class: 'rt-tok' }, tokens), color = teamOf[u.side].color;
      mk('circle', { r: R, class: 'rt-disc', style: `stroke:${color}` }, g);
      const timer = mk('circle', { r: R + .07, class: 'rt-timer', 'stroke-dasharray': ring, transform: 'rotate(-90)' }, g);
      const im = mk('image', { href: u.img || '', x: -.56, y: -.6, width: 1.12, height: 1.12 }, g); im.addEventListener('error', () => { if (u.img2 && im.getAttribute('href') !== u.img2) im.setAttribute('href', u.img2); });
      const top = mk('g', {}, bars);   // HP bars are drawn above every token, so a crowd can't hide them
      mk('rect', { x: -.5, y: -.74, width: 1, height: .13, rx: .06, class: 'rt-hpbg' }, top);
      const hp = mk('rect', { x: -.5, y: -.74, width: 1, height: .13, rx: .06 }, top);
      const st = mk('text', { y: .62, class: 'rt-st' }, top);
      return { g, top, hp, timer, im, st, href: u.img };
    });
    const spot = (u, time) => { const n = u.path.length / 3, f = Math.min(n - 1, Math.max(0, time / rec.dt)), i = Math.floor(f); return [i, Math.min(n - 1, i + 1), f - i]; };
    const at = (u, time) => { const p = u.path; let [i, j, k] = spot(u, time); if (Math.abs(p[i * 3] - p[j * 3]) + Math.abs(p[i * 3 + 1] - p[j * 3 + 1]) > 300) k = k < .5 ? 0 : 1;   /* sent back in somewhere else: jump, don't glide */ return [(p[i * 3] + (p[j * 3] - p[i * 3]) * k) / 50, (p[i * 3 + 1] + (p[j * 3 + 1] - p[i * 3 + 1]) * k) / 50]; };
    const timerAt = (u, time) => { const p = u.path, [i, j, k] = spot(u, time), a = p[i * 3 + 2], b = p[j * 3 + 2]; return a < 0 ? -1 : b < a ? (k > .5 ? Math.max(0, b) : a) / 20 : (a + (b - a) * k) / 20; };   // −1 = off the field (on the bench, inside Dondozo)
    const put = (n, k, v) => { const c = n.was ??= {}; if (c[k] !== v) { c[k] = v; n.setAttribute(k, v); } }, look = (n, k, v) => { const c = n.look ??= {}; if (c[k] !== v) { c[k] = v; n.style[k] = v; } };   // only touch the page when something changed
    // Everything at one moment, worked out from the events up to it. Going forward carries on from the last moment; going back starts over.
    let S = null; const rows = []; el.querySelectorAll('[data-u]').forEach(r => { rows[+r.dataset.u] = { r, nm: r.querySelector('[data-nm]'), tags: r.querySelector('[data-tags]'), hp: r.querySelector('[data-hp]'), bar: r.querySelector('i') }; });
    const stateAt = time => {
      if (!S || time < S.t) S = { n: 0, field: '', hz: [], lv: null, tk: {}, s: rec.units.map(u => ({ hp: u.hp, max: u.hp, name: u.name, img: u.img, img2: u.img2, tag: '', died: null, act: null })) };
      S.t = time;
      while (S.n < rec.ev.length && rec.ev[S.n].t <= time) { const e = rec.ev[S.n++];
        for (const [i, name, max, img, img2] of e.nm || []) Object.assign(S.s[i], { name, max, img, img2 });
        e.was = Object.fromEntries((e.hp || []).map(([i]) => [i, S.s[i].hp]));
        for (const [i, h] of e.hp || []) { S.s[i].hp = h; S.s[i].died = h <= 0 ? e.t : null; }
        if (e.lv) S.lv = e.lv; if (e.tk) S.tk = e.tk;
        for (const [i, g] of e.st || []) S.s[i].tag = g;
        if (e.a != null) S.s[e.a].act = e; if (e.f != null) S.field = e.f; if (e.hz) S.hz = e.hz; }
      return S;
    };
    const line = e => `<div${e.a != null ? ` style="border-left-color:${esc(teamOf[rec.units[e.a].side].color)}"` : ''}><span class="muted">${clock(e.t)}</span> ${e.l.map(x => esc(x)).join('<br>')}</div>`;
    const draw = dtReal => {
      const { s, n, field, hz, lv, tk } = stateAt(t), pos = rec.units.map(u => at(u, t));
      rec.units.forEach((u, i) => {
        const k = toks[i], st = s[i], gone = st.died != null ? Math.min(1, (t - st.died) / .6) : 0; let [x, y] = pos[i];
        if (st.act?.b && !st.act.far && t - st.act.t < .3) { const [bx, by] = at(rec.units[st.act.b[0]], st.act.t), l = Math.hypot(bx - x, by - y) || 1, q = Math.sin((t - st.act.t) / .3 * Math.PI) * .4; x += (bx - x) / l * q; y += (by - y) / l * q; }   // close attacks: a quick lunge
        const fill = timerAt(u, t), away = fill < 0 && st.hp > 0; hide = gone >= 1 || away || (fill < 0 && st.died == null); look(k.g, 'display', hide ? 'none' : ''); look(k.top, 'display', hide || st.hp <= 0 ? 'none' : ''); if (hide) return; look(k.g, 'opacity', /CHG/.test(st.tag) ? .55 : 1 - gone);
        if (k.href !== st.img) { k.href = st.img; k.im.setAttribute('href', st.img || ''); u.img2 = st.img2; }   // changed form
        const short = (st.tag.match(/BRN|PSN|TOX|PAR|SLP|FRZ/) || [''])[0]; if (k.st.textContent !== short) k.st.textContent = short; put(k.g, 'transform', `translate(${x.toFixed(3)} ${y.toFixed(3)}) scale(${(1 - gone * .5).toFixed(2)})`);
        put(k.top, 'transform', `translate(${x.toFixed(3)} ${y.toFixed(3)})`);
        const f = st.hp / st.max; put(k.hp, 'width', Math.max(0, f)); put(k.hp, 'class', f > .5 ? 'rt-good' : f > .2 ? 'rt-mid' : 'rt-low');
        put(k.timer, 'stroke-dashoffset', (ring * (1 - Math.max(0, fill))).toFixed(2));
      });
      // Effects of the last second: shots flying, damage numbers floating up
      let h = '';
      for (let i = n - 1; i >= 0 && t - rec.ev[i].t < 1; i--) { const e = rec.ev[i], age = t - e.t, c = COLOR[e.y] || '#888', from = e.a != null ? at(rec.units[e.a], e.t) : null, text = (e.l || []).join(' ');
        for (const [, x, y] of e.ko || []) h += `<text x="${x}" y="${y - .3 - age * .6}" class="rt-num big" opacity="${Math.min(1, 2 - age * 2)}">KO!</text>`;   // it used a life: knocked out here, back in elsewhere
        const back = (e.ko || []).map(k => k[0]);
        if (from && !e.b && age < .5) h += `<circle cx="${from[0]}" cy="${from[1]}" r="${.5 + age * 1.2}" fill="none" stroke="${c}" stroke-width=".08" opacity="${1 - age * 2}"/>`;   // a move on itself or the whole field
        for (const bi of e.b || []) { const [bx, by] = at(rec.units[bi], e.t);
          if (e.far && age < .3) { const q = age / .3, x = from[0] + (bx - from[0]) * q, y = from[1] + (by - from[1]) * q; h += `<line x1="${from[0]}" y1="${from[1]}" x2="${x}" y2="${y}" stroke="${c}" stroke-width=".12" stroke-linecap="round" opacity=".55"/><circle cx="${x}" cy="${y}" r=".2" fill="${c}"/>`; }
          else if (age > .1 && age < .5) h += `<circle cx="${bx}" cy="${by}" r="${.4 + age}" fill="none" stroke="${c}" stroke-width=".1" opacity="${1 - age * 2}"/>`; }
        if (age > (e.far ? .25 : .1)) { const op = Math.min(1, 2 - age * 2), num = (x, y, words, cls) => { h += `<text x="${x}" y="${y - .95 - age * .6}" class="rt-num${cls}" opacity="${op}">${words}</text>`; };
          for (const [bi, hp] of e.hp || []) { if (back.includes(bi)) continue; const [x, y] = at(rec.units[bi], e.t), diff = hp - e.was[bi]; if (diff) num(x, y, diff > 0 ? '+' + diff : -diff + (/critical/i.test(text) ? '!' : ''), diff > 0 ? ' up' : /critical/i.test(text) ? ' big' : ''); }
          if (e.b && !e.hp && /missed|out of reach|avoids/i.test(text)) { const [x, y] = at(rec.units[e.b[0]], e.t); num(x, y, 'Miss', ''); }
          else if (e.b && !e.hp && /protect/i.test(text)) { const [x, y] = at(rec.units[e.b[0]], e.t); num(x, y, 'Blocked', ''); } } }
      const HZ = { spikes: '▲', rocks: '◆', tspikes: '☠', web: '✳' }, hkey = JSON.stringify(hz); if (tiles.dataset.k !== hkey) { tiles.dataset.k = hkey; tiles.innerHTML = hz.map(([x, y, k, sd]) => `<text x="${x}" y="${y + .2}" font-size=".55" text-anchor="middle" class="rt-haz" fill="${esc(teamOf[sd]?.color || '#888')}">${HZ[k] || '▲'}</text>`).join(''); }
      const fe = $('.rt-field'); fe.hidden = !field; if (fe.textContent !== field) fe.textContent = field;
      fx.innerHTML = h;
      // Camera: follow the ones still standing, or show the whole map
      const live = pos.filter((_, i) => s[i].died == null ? timerAt(rec.units[i], t) >= 0 : t - s[i].died < .6), box = svg.getBoundingClientRect(), shape = (box.width / box.height) || 1.4;
      let want = [0, 0, rec.w, rec.h];
      if (follow && live.length) { const xs = live.map(p => p[0]), ys = live.map(p => p[1]), x0 = Math.min(...xs) - 1.6, x1 = Math.max(...xs) + 1.6, y0 = Math.min(...ys) - 1.8, y1 = Math.max(...ys) + 1.6;
        let w = Math.max(8, x1 - x0), hh = Math.max(6, y1 - y0); if (w / hh < shape) w = hh * shape; else hh = w / shape; want = [(x0 + x1 - w) / 2, (y0 + y1 - hh) / 2, w, hh]; }
      cam = cam && dtReal != null ? cam.map((v, i) => v + (want[i] - v) * Math.min(1, dtReal * 3)) : want;
      svg.setAttribute('viewBox', cam.map(v => v.toFixed(3)).join(' '));
      $('.rt-time').textContent = clock(t) + ' / ' + clock(rec.dur); if (document.activeElement !== bar || playing) bar.value = t;
      if (n !== shown) { shown = n;
        rows.forEach(({ r, nm, tags, hp, bar }, i) => { const x = s[i], off = x.hp > 0 && timerAt(rec.units[i], t) < 0 && !/INSIDE/.test(x.tag), key = [x.name, x.tag, x.hp, x.max, off, Array.isArray(lv) ? lv[i] : ''].join('|'); if (r.key === key) return; r.key = key;   // only rows that changed
          const f = x.hp / x.max; nm.textContent = x.name; r.classList.toggle('out', x.hp <= 0); hp.textContent = x.hp > 0 ? `${x.hp}/${x.max}` : 'KO'; bar.style.width = f * 100 + '%'; bar.className = f > .5 ? 'good' : f > .2 ? 'mid' : 'low';
          tags.innerHTML = [off ? 'Bench' : '', Array.isArray(lv) && lv[i] > 0 ? '♥' + lv[i] : '', ...(x.tag ? x.tag.replace(/PER (\d+)/, 'PER$1').split(' ') : [])].filter(Boolean).map(v => `<span class="pill rt-tag">${esc(v)}</span>`).join(''); });
        rec.teams.forEach(tm => { const mine = s.filter((_, i) => rec.units[i].side === tm.id); el.querySelector(`[data-left="${CSS.escape(tm.id)}"]`).textContent = [`${mine.filter(x => x.hp > 0).length} of ${mine.length} left`, `${tk[tm.id] || 0} KO${tk[tm.id] === 1 ? '' : 's'}`, lv && !Array.isArray(lv) ? `♥ ${lv[tm.id] || 0}` : ''].filter(Boolean).join(' · '); });
        $('[data-score]').innerHTML = scoreboard(rec.teams.map(tm => { const mine = s.filter((_, i) => rec.units[i].side === tm.id); return { name: tm.name, color: tm.color, left: mine.filter(x => x.hp > 0).length, of: mine.length, kos: tk[tm.id] || 0, lives: lv && !Array.isArray(lv) ? lv[tm.id] || 0 : null, hp: mine.reduce((p, x) => p + x.hp, 0) / (mine.reduce((p, x) => p + x.max, 0) || 1) }; }), esc);
        $('.rt-log').innerHTML = rec.ev.slice(Math.max(0, n - 90), n).filter(e => e.l).slice(-30).reverse().map(line).join('') || '<span class="muted">Nobody has attacked yet.</span>'; }
      const over = t >= rec.dur, end = $('.rt-end');
      if (over && end.hidden) { const w = teamOf[rec.winner], mvp = [...rec.units].sort((p, q) => q.kos - p.kos || q.dealt - p.dealt)[0];
        end.innerHTML = `<b style="font-size:1.4rem">${w ? `${esc(w.name)} wins!` : rec.why === 'out' ? `${(rec.outs || []).map(x => esc(teamOf[x]?.name || '?')).join(' and ')} ${rec.outs?.length === 1 ? 'is' : 'are'} out!` : 'Draw.'}</b><span>${rec.why === 'time' ? 'Time ran out (most KOs, then HP left). ' : rec.why === 'kos' ? `First to ${rec.ends?.kos} KOs. ` : ''}Top Pokémon: ${esc(mvp.name)}, ${mvp.kos} KO${mvp.kos === 1 ? '' : 's'} and ${mvp.dealt} damage.</span>${rec.teams.length > 2 ? `<span class="muted" style="margin-top:4px">${[...rec.teams].sort((p, q) => p.place - q.place).map(x => `${x.place}. ${esc(x.name)} (${x.kos} KO${x.kos === 1 ? '' : 's'})`).join(' · ')}</span>` : ''}`; }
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
  return { simulate, play, scoreboard, pack, unpack, LIMITS, VERSION, dials: T };
})();
