#!/usr/bin/env node
// Twin check: runs the three.js page's own code next to icestack.py and compares them number by number.
// The page code is cut out of ../../ThreeJS/ThreeJSIceStack/index.html by its section markers ("ice: rounded cubes"
// to "controls", "sizing" to "loop", "loop" to "visit counter") and by named lines, as the page's own
// checks/physics-check.mjs does, and run in Node on that repo's vendored three.js r170 and cannon-es 0.20.0 with a
// seeded Math.random and stub DOM objects. Nothing is copied from the page into this file.
//
// What is compared (all to 1e-9: a value differs only when it is off by more than 1e-9 both absolutely and relatively):
//   setup  the page's constants, the 256x256 frost normal map, the 18-cube drop layout (sizes, positions, cannon-es
//          quaternions, spins, masses, inertia, melt lives, every spill and droplet outline), camera distance and
//          position, projected points and click rays for three terminal sizes
//   fall   a spinning cube in free fall in the page's cannon-es world, 30 steps of 1/60 s (position, velocity,
//          quaternion, angular velocity): icestack.py's integrator and damping against cannon-es's
//   melt   the page's animation loop for 1720 frames of 0.05 s with the physics replaced by a fixed script: melting,
//          the 0.5 s refit (mass, AABB inertia), puddle growth, removal past MAX_CUBES, drying, status text, camera drift
// The page's Math.random is the seeded one physics-check.mjs uses, three.js's UUID draws included (see load()).
// Not compared: anything after the first contact. cannon-es's contacts are not ported (see icestack.py --selftest).
//
// new Function is how the page's own checks run its code: this file reads only the local sibling repository's
// index.html and vendored libraries, never anything from the network, and interpolates nothing else into the code.
//
// Usage: node checks/js-twin.mjs [--control]
// Exit 0 match, 1 differ, 2 cannot run. --control adds 1e-7 to the page's SIZE first, so it must exit 1.
import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
process.on('uncaughtException', (e) => { console.error(e); process.exit(2); });   // a crash is 'cannot run' (2), not 'differs' (1)

const TOL = 1e-9;
const CONTROL = process.argv.includes('--control');
const MELT_FRAMES = 1720;
const SEED = 977;
const repo = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const pageDir = resolve(repo, '../../ThreeJS/ThreeJSIceStack');
const page = join(pageDir, 'index.html');
const vendor = join(pageDir, 'checks/vendor');

function cannot(msg) {
  console.error(msg);
  process.exit(2);
}

if (!existsSync(page)) cannot(`Twin page not found: ${page}\nCheck out ThreeJSIceStack at ../../ThreeJS/ThreeJSIceStack, relative to this repository.`);
for (const f of ['three.module.js', 'cannon-es.js', 'RoundedBoxGeometry.js']) {
  if (!existsSync(join(vendor, f))) cannot(`Missing ${join(vendor, f)}.\nFetch three.js r170 and cannon-es 0.20.0 into that folder as ThreeJSIceStack/AGENTS.md ("Verification") shows.`);
}
const THREE = await import(pathToFileURL(join(vendor, 'three.module.js')));
const CANNON = await import(pathToFileURL(join(vendor, 'cannon-es.js')));
const { RoundedBoxGeometry } = await import(pathToFileURL(join(vendor, 'RoundedBoxGeometry.js')));

let html = readFileSync(page, 'utf8');
if (CONTROL) {
  if (!html.includes('const SIZE = 0.28')) cannot('control: "const SIZE = 0.28" not found in the page');
  html = html.replace('const SIZE = 0.28', 'const SIZE = 0.28 + 1e-7');
}
const section = (from, to) => {
  const a = html.indexOf(from);
  const b = html.indexOf(to, a);
  if (a < 0 || b < 0) cannot(`page section "${from}" ... "${to}" not found in ${page}`);
  return html.slice(a, b);
};
const line = (re, what) => {
  const m = html.match(re);
  if (!m) cannot(`${what} not found in ${page}`);
  return m[0];
};
const num = (re, what) => Number(line(re, what).match(re)[1]);

const seeded = (seed) => { let s = seed; return () => ((s = (s * 16807) % 2147483647) / 2147483647); };
const v3 = (v) => [v.x, v.y, v.z];

// ---------- the page's constants ----------
function constants(P) {
  const head = new Function('THREE', `${[
    line(/^const TOP_W = .*$/m, 'TOP_W'), line(/^const EYE = .*$/m, 'EYE'), line(/^const WINDOW_AZ = .*$/m, 'WINDOW_AZ'),
    line(/^const SUN = .*$/m, 'SUN'), line(/^const PLANK_TILE = .*$/m, 'PLANK_TILE'), line(/^const BASE_H = .*$/m, 'BASE_H'),
    line(/^const BASE_W = .*$/m, 'BASE_W'), line(/^const LOOK = .*$/m, 'LOOK'), line(/^const VIEW_DIR = .*$/m, 'VIEW_DIR'),
  ].join('\n')}
return { TOP_W, TOP_D, TOP_T, FLOOR_Y, EYE, WINDOW_AZ, SUN, PLANK_TILE, BASE_H, BASE_W, BASE_D, TILE, LOOK, VIEW_DIR };`)(THREE);
  const [ii, iflo] = P.world.contactmaterials;
  const ice = P.iceMat, water = P.waterMat;
  const sun = line(/new THREE\.DirectionalLight\(0x([0-9a-f]+), ([\d.]+)\)/, 'the sun light').match(/0x([0-9a-f]+), ([\d.]+)/);
  const stoolXs = line(/for \(const sx of \[([-\d., ]+)\]\)/, 'the stool positions').match(/\[([-\d., ]+)\]/)[1].split(',').map(Number);
  const seat = line(/new THREE\.CylinderGeometry\(([\d.]+), [\d.]+, ([\d.]+), 40\)/, 'the stool seat').match(/\(([\d.]+), [\d.]+, ([\d.]+),/);
  return {
    TOP_W: head.TOP_W, TOP_D: head.TOP_D, TOP_T: head.TOP_T, FLOOR_Y: head.FLOOR_Y, EYE: head.EYE,
    SKY_RADIUS: num(/new GroundedSkybox\(roomPhoto, EYE, ([\d.]+)\)/, 'the skybox radius'),
    PLANK_TILE: head.PLANK_TILE, TILE: head.TILE, BASE_W: head.BASE_W, BASE_D: head.BASE_D, BASE_H: head.BASE_H,
    STOOL_XS: stoolXs, SEAT_Y: num(/const seatY = (-?[\d.]+);/, 'seatY'), SEAT_R: Number(seat[1]), SEAT_H: Number(seat[2]),
    STOOL_TINT: parseInt(line(/color: 0x([0-9a-f]+), roughness: 0\.55/, 'the stool tint').match(/0x([0-9a-f]+)/)[1], 16),
    CUBE_RADIUS: num(/const cubeGeo = new RoundedBoxGeometry\(1, 1, 1, 4, ([\d.]+)\)/, 'cubeGeo'),
    TOP_FILLET: num(/new RoundedBoxGeometry\(TOP_W, TOP_T, TOP_D, 4, ([\d.]+)\)/, 'topGeo'),
    GRAVITY: P.world.gravity.y, ICE_ICE: [ii.friction, ii.restitution], ICE_FLOOR: [iflo.friction, iflo.restitution],
    HALF_X: P.HALF_X, HALF_Z: P.HALF_Z, SIZE: P.SIZE, MAX_CUBES: P.MAX_CUBES, EDGE_R: num(/const EDGE_R = ([\d.]+)/, 'EDGE_R'),
    FOV: P.cam.fov, LOOK: v3(head.LOOK), VIEW_DIR: v3(head.VIEW_DIR), CAM_DIST0: num(/let camDist = ([\d.]+);/, 'camDist'),
    WINDOW_AZ: head.WINDOW_AZ, SUN: v3(head.SUN), SUN_INTENSITY: Number(sun[2]), SUN_COLOR: parseInt(sun[1], 16),
    SHADOW_INTENSITY: num(/sun\.shadow\.intensity = ([\d.]+)/, 'shadow intensity'),
    EXPOSURE: num(/toneMappingExposure = ([\d.]+)/, 'toneMappingExposure'),
    ICE: [ice.roughness, ice.thickness, ice.ior, ice.attenuationColor.r, ice.attenuationColor.g, ice.attenuationColor.b,
      ice.attenuationDistance, ice.clearcoat, ice.clearcoatRoughness, ice.normalScale.x, ice.envMapIntensity],
    WATER: [water.roughness, water.thickness, water.ior, water.attenuationColor.r, water.attenuationColor.g,
      water.attenuationColor.b, water.attenuationDistance, water.envMapIntensity],
    WOOD_COAT: line(/roughness: 1, clearcoat: ([\d.]+), clearcoatRoughness: ([\d.]+),\n\}\);/, 'the worktop coat').match(/clearcoat: ([\d.]+), clearcoatRoughness: ([\d.]+)/).slice(1).map(Number),
  };
}

// ---------- the page, loaded ----------
// The page's head lines the sections need, its ice/physics section, its sizing section (resize(), the first
// dropRandom(18, 140)) and its animation loop, with stubs for what a browser would provide.
const pageCode = [
  line(/^const reduceMotion = .*$/m, 'reduceMotion').replace(/window\.matchMedia\(.*\);/, '({ matches: false });'),
  line(/^const cam = new THREE\.PerspectiveCamera\(.*$/m, 'cam'),
  line(/^const LOOK = .*$/m, 'LOOK'), line(/^const VIEW_DIR = .*$/m, 'VIEW_DIR'), line(/^const TOP_W = .*$/m, 'TOP_W'),
  'Math.random = globalThis.__pageRandom;',
  section('/* ---------- ice: rounded cubes', '/* ---------- controls'),
  section('/* ---------- sizing', '/* ---------- loop'),
  section('/* ---------- loop', '// visit counter'),
].join('\n');

// Math.random is seeded at the "ice" marker, exactly where physics-check.mjs's run starts, and shared with three.js:
// its generateUUID draws in between the page's own draws, which icestack.py replays (three_uuids), so a seed gives
// the same cubes as the page's checks. The head lines before the marker get a throwaway generator.
function load(seed, win) {
  Math.random = seeded(seed + 1);
  globalThis.__pageRandom = seeded(seed);
  const shapes = [];
  const timers = [];
  const clock = { dt: 0.05 };
  const T3 = {
    ...THREE,
    Clock: class { getDelta() { return clock.dt; } },
    Shape: class extends THREE.Shape { constructor(pts) { super(pts); shapes.push(pts.map((p) => [p.x, p.y])); } },
  };
  const status = { textContent: '' };
  let loop = null;
  const stubs = {
    scene: { add() {}, remove() {} },
    document: { createElement: () => ({ getContext: () => ({ createImageData: (w, h) => ({ data: new Uint8ClampedArray(w * h * 4) }), putImageData(img) { frost.push(img.data); } }) }) },
    window: win,
    renderer: { setSize() {}, setAnimationLoop(fn) { loop = fn; }, render() {} },
    status,
    setTimeout: (fn, ms) => { timers.push({ fn, ms, order: timers.length }); },
  };
  const frost = [];
  const P = new Function('THREE', 'CANNON', 'RoundedBoxGeometry', ...Object.keys(stubs),
    `${pageCode}
return { world, cubes, puddles, dropCube, dropRandom, resize, cam, LOOK, iceMat, waterMat, HALF_X, HALF_Z, SIZE, MAX_CUBES,
  camDist: () => camDist, t: () => t };`)(T3, CANNON, RoundedBoxGeometry, ...Object.values(stubs));
  let k = 0;
  // Fire every pending setTimeout in time order, tagging each new cube with its drop index and its outlines.
  P.fire = () => {
    const due = timers.splice(0).sort((a, b) => a.ms - b.ms || a.order - b.order);
    for (const tm of due) {
      const before = shapes.length;
      tm.fn();
      const c = P.cubes[P.cubes.length - 1];
      c.k = k++;
      c.outlines = shapes.slice(before);
    }
  };
  P.drop = (x, z) => {
    const before = shapes.length;
    P.dropCube(x, z);
    const c = P.cubes[P.cubes.length - 1];
    c.k = k++;
    c.outlines = shapes.slice(before);
    return c;
  };
  P.frost = frost;
  P.loop = () => loop();
  P.status = status;
  P.clock = clock;
  return P;
}

function cubeRecord(c) {
  const b = c.body, q = b.quaternion;
  return {
    k: c.k, s: c.s, p: v3(b.position), q: [q.x, q.y, q.z, q.w], w: v3(b.angularVelocity), mass: b.mass, inertia: v3(b.inertia), life: c.life,
    puddle: {
      rot: c.puddle.rotation.y, spill: c.outlines[0],
      drops: c.puddle.children.slice(1).map((d, i) => ({ p: [d.position.x, d.position.z], s: d.scale.x, outline: c.outlines[i + 1] })),
    },
  };
}

// The same rows as icestack.py --dump-setup.
const SIZES = [[120, 76], [80, 76], [240, 116]];
function dumpSetup() {
  const win = { innerWidth: 120, innerHeight: 76, addEventListener() {} };
  const P = load(SEED, win);
  const out = [{ constants: constants(P) }, { frost: Array.from(P.frost[0]) }];
  P.fire();
  for (const c of P.cubes) out.push(cubeRecord(c));
  // The page's click handler, cut out by name, with its dropCube swapped for a recorder.
  const clickBody = line(/canvas\.addEventListener\('pointerdown', \(e\) => \{\n[\s\S]*?\n\}\);/, 'the click handler')
    .replace(/^[^\n]*\n/, '').replace(/\n\}\);$/, '');
  const rayLines = [line(/^const raycaster = .*$/m, 'raycaster'), line(/^const floorPlane = .*$/m, 'floorPlane'), line(/^const hit = .*$/m, 'hit')].join('\n');
  const LOOK = P.LOOK;
  const PROBES = [[-3.5, 0, -2.1], [3.5, 0, -2.1], [3.5, 0, 2.1], [-3.5, 0, 2.1], v3(LOOK), [0, 0, 0], [-3.3, -2.3, 1.85], [1.2, 0.3, -0.4]];
  const RAYS = [[-0.9, -0.9], [0.9, -0.9], [0, 0], [-0.5, 0.4], [0.7, 0.85], [0.95, -0.2]];
  for (const [W, H] of SIZES) {
    win.innerWidth = W;
    win.innerHeight = H;
    P.resize();
    P.cam.updateMatrixWorld();
    const hits = [];
    const click = new Function('THREE', 'cam', 'window', 'dropCube', `${rayLines}\nreturn (e) => {\n${clickBody}\n};`)(
      THREE, P.cam, win, (x, z) => hits.push([x, z]));
    for (const [nx, ny] of RAYS) {
      const n = hits.length;
      click({ clientX: ((nx + 1) / 2) * W, clientY: ((1 - ny) / 2) * H });
      if (hits.length === n) hits.push(null);
    }
    out.push({
      size: [W, H], camDist: P.camDist(), pos: v3(P.cam.position),
      ndc: PROBES.map((p) => { const v = new THREE.Vector3(...p).project(P.cam); return [v.x, v.y]; }),
      hits,
    });
  }
  return out;
}

// The same rows as icestack.py --dump-fall: physics-check's free fall, with the spin left on.
function dumpFall() {
  const P = load(11, { innerWidth: 120, innerHeight: 76, addEventListener() {} });
  const c = P.drop(0, 0);
  const b = c.body;
  const out = [];
  for (let n = 1; n <= 30; n++) {
    P.world.step(1 / 60);
    out.push({ step: n, p: v3(b.position), v: v3(b.velocity), q: [b.quaternion.x, b.quaternion.y, b.quaternion.z, b.quaternion.w], w: v3(b.angularVelocity) });
  }
  return out;
}

// The same rows as icestack.py --dump-melt: the page's loop with world.fixedStep replaced by a script.
function dumpMelt(frames) {
  const P = load(SEED, { innerWidth: 120, innerHeight: 76, addEventListener() {} });
  P.fire();
  let f = 0;
  P.world.fixedStep = () => {
    f++;
    for (const c of P.cubes) c.body.interpolatedPosition.set(c.body.position.x + 0.001 * f, (c.k + f) % 7 < 4 ? 0 : 1, c.body.position.z);
  };
  P.clock.dt = 0.05;
  const out = [];
  for (let fr = 1; fr <= frames; fr++) {
    if (fr === 40) {
      P.dropRandom(60, 120);
      P.fire();
    }
    P.loop();
    const row = {
      f: fr, t: P.t(), status: P.status.textContent, cam: v3(P.cam.position), n: P.cubes.length, np: P.puddles.length,
      size: P.cubes.reduce((s, c) => s + c.mesh.scale.x, 0), wet: P.cubes.reduce((s, c) => s + c.puddle.scale.x, 0),
    };
    if (fr % 7 === 0) {
      row.cubes = P.cubes.map((c) => [c.k, c.mesh.scale.x, c.shape.halfExtents.x, c.body.mass, c.lastFit, c.puddle.scale.x,
        c.puddle.position.x, c.puddle.position.z, ...v3(c.body.inertia), ...c.body.invInertiaWorld.elements]);
      row.dry = P.puddles.map((p) => [p.fade, p.mesh.scale.x]);
    }
    out.push(row);
  }
  return out;
}

function python(args) {
  let text;
  try {
    text = execFileSync('python3', ['-B', join(repo, 'icestack.py'), ...args], { encoding: 'utf8', maxBuffer: 1 << 28 });
  } catch (err) {
    cannot(`icestack.py ${args.join(' ')} failed: ${err.message}`);
  }
  return text.trim().split('\n').map((l) => JSON.parse(l));
}

function compare(name, js, py) {
  const s = { values: 0, bad: 0, maxAbs: 0, maxRel: 0, worst: '', first: '' };
  const walk = (x, y, path) => {
    if (typeof x === 'number' && typeof y === 'number') {
      s.values++;
      const d = Math.abs(x - y);
      const rel = d === 0 ? 0 : d / Math.max(Math.abs(x), Math.abs(y));
      if (d > s.maxAbs) { s.maxAbs = d; s.worst = path; }
      s.maxRel = Math.max(s.maxRel, rel);
      // NaN on one side only must count: NaN > TOL is false, so test for 'not within' instead.
      const within = (Number.isNaN(x) && Number.isNaN(y)) || d <= TOL || rel <= TOL;
      if (!within && !s.bad++) s.first = `${path}: js ${x} python ${y}`;
    } else if (Array.isArray(x) && Array.isArray(y) && x.length === y.length) {
      x.forEach((v, i) => walk(v, y[i], `${path}[${i}]`));
    } else if (x && y && typeof x === 'object' && typeof y === 'object' && !Array.isArray(x) && !Array.isArray(y)) {
      const keys = new Set([...Object.keys(x), ...Object.keys(y)]);
      for (const k of keys) walk(x[k], y[k], `${path}.${k}`);
    } else {
      s.values++;
      if (x !== y && !s.bad++) s.first = `${path}: js ${JSON.stringify(x)} python ${JSON.stringify(y)}`;
    }
  };
  if (js.length !== py.length) {
    s.bad++;
    s.first = `line count: js ${js.length} python ${py.length}`;
  } else {
    js.forEach((row, i) => walk(row, py[i], `line ${i + 1}`));
  }
  console.log(`${s.bad ? 'FAIL' : 'PASS'}  ${name}: ${js.length} lines, ${s.values} values, ${s.bad} beyond ${TOL}, ` +
    `max abs diff ${s.maxAbs.toExponential(3)}${s.worst ? ` (${s.worst})` : ''}, max rel diff ${s.maxRel.toExponential(3)}`);
  if (s.bad) console.log(`      first difference: ${s.first}`);
  return s.bad === 0;
}

console.log(`page: ${page}`);
if (CONTROL) console.log('control run: the page\'s SIZE is nudged by 1e-7, the comparison must fail');
const ok1 = compare('--dump-setup', dumpSetup(), python(['--dump-setup', '--seed', String(SEED)]));
const ok2 = compare('--dump-fall', dumpFall(), python(['--dump-fall']));
const ok3 = compare(`--dump-melt ${MELT_FRAMES}`, dumpMelt(MELT_FRAMES), python(['--dump-melt', String(MELT_FRAMES), '--seed', String(SEED)]));
process.exit(ok1 && ok2 && ok3 ? 0 : 1);
