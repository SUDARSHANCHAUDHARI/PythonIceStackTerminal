#!/usr/bin/env python3
"""Frosted ice cubes dropping, stacking and melting on a walnut kitchen island, for the terminal
(truecolor half blocks, no dependencies).

Run:       python3 icestack.py [--seed N]
Snapshot:  python3 icestack.py --at 12 [--seed N]   (one plain-text frame)
Checks:    python3 icestack.py --selftest | --dump-setup | --dump-fall | --dump-melt FRAMES

Keys:  D drop 8 · S shake · C clear (as the page's buttons) · Space pause · R restart with the next seed · Q/Esc quit
Mouse: click anywhere to drop a cube there.

The PAGE section is a line-for-line port of the pure parts of the three.js page (ThreeJSIceStack/index.html): the
seeded drop layout, the frost normal map, the spill outlines, the melt and puddle loop, the camera and the click ray.
checks/js-twin.mjs runs the page's own code next to this file and compares them number by number.
The PHYSICS section is a re-implementation, not a port: the page uses cannon-es, a whole engine. This file follows
cannon-es's method (its integrator and damping exactly, its SPOOK Gauss-Seidel solver and friction bound) with its
own box contact code, so after the first contact the two simulations differ step by step.
The LOOK section draws the scene per pixel from the page's materials and lights and from tables baked once from the
page's own textures; it approximates the WebGL picture and is not compared number by number.
"""
import argparse
import base64
import json
import math
import os
import re
import select
import shutil
import signal
import sys
import time
import zlib
from array import array

try:
    import termios
    import tty
except ImportError:  # non-POSIX: run without keyboard or mouse controls
    termios = tty = None


# ================================= PAGE (port of the page's pure logic) =================================
# Numbers are the page's own; the comment gives the index.html line they come from.

TOP_W, TOP_D, TOP_T, FLOOR_Y = 7, 4.2, 0.22, -2.3     # L147
EYE = 4.1                                             # L149: the room photo was taken this high above the floor
SKY_RADIUS = 80                                       # L152: GroundedSkybox(roomPhoto, EYE, 80)
PLANK_TILE = 5.1                                      # L216: world units per repeat of the walnut photo
TOP_FILLET = 0.05                                     # L246: RoundedBoxGeometry(TOP_W, TOP_T, TOP_D, 4, 0.05)
BASE_W, BASE_D, TILE = TOP_W - 0.4, TOP_D - 0.5, 3.26  # L271
BASE_H = -TOP_T - FLOOR_Y                             # L265
STOOL_XS = (-1.7, 0, 1.7)                             # L300
STOOL_Z = TOP_D / 2 + 0.75                            # L320
SEAT_Y, SEAT_R, SEAT_H = -0.78, 0.34, 0.07            # L302-303
LEG_TOP_R, LEG_FOOT_R = 0.22, 0.36                    # L308-309
RING_R, RING_Y = 0.31, FLOOR_Y + 0.55                 # L316-318
STOOL_TINT = 0xd9b485                                 # L298
CUBE_RADIUS = 0.14                                    # L374: RoundedBoxGeometry(1, 1, 1, 4, 0.14), scaled by the cube size
GRAVITY = -9.82                                       # L411
ICE_ICE = (0.08, 0.1)                                 # L415: friction, restitution
ICE_FLOOR = (0.16, 0.12)                              # L416 (the floor and the four walls share floorP)
HALF_X, HALF_Z = 3.0, 1.9                             # L417: the invisible walls
SIZE, MAX_CUBES = 0.28, 70                            # L431
SLEEP_SPEED = 0.05                                    # L442
EDGE_R = 0.05                                         # L483: puddles are clipped this far inside the worktop edge
FOV = 35                                              # L110
LOOK = (0.4, -0.4, 0.0)                               # L111
VIEW_DIR_RAW = (-3.6, 4.0, 7.2)                       # L112
CAM_DIST0, CAM_DIST_MIN = 9.6, 8.6                    # L511, L518
DRIFT_RATE, DRIFT_AMP = 0.07, 0.5                     # L576
FIXED_DT, MAX_SUBSTEPS, DT_MAX = 1 / 60, 5, 0.05      # L533, L531
REFIT_EVERY = 0.5                                     # L542
FADE_TIME = 8                                         # L569
EXPOSURE = 1.05                                       # L102
SUN_INTENSITY, SHADOW_INTENSITY = 1.8, 0.45           # L167, L174
SUN_COLOR = 0xfffaf2                                  # L167
ICE = dict(roughness=0.16, thickness=0.7, ior=1.31, attenuation=0xa9dcf5, distance=0.35, clearcoat=1,
           coat_roughness=0.2, normal_scale=0.45, env=1.6)                                    # L358-373
WATER = dict(roughness=0.02, thickness=0.04, ior=1.33, attenuation=0xe6eef2, distance=0.3, env=1.4)   # L376-381
WOOD_COAT, WOOD_COAT_ROUGH = 0.6, 0.25                # L218
INITIAL_DROPS, INITIAL_GAP = 18, 140                  # L525
DROP8, DROP8_GAP = 8, 120                             # L500
TITLE = "Ice Stack"                                   # L67
HINT = "Click anywhere to drop a cube \u00b7 they melt as you watch"   # L75

VIEW_DIR = None   # set below, normalised as three.js does
WINDOW_AZ = math.atan2(0.4599, 0.8263)                # L165
SUN_UP = 33 * (math.pi / 180)                         # L165: THREE.MathUtils.degToRad(33)
SUN = (math.cos(SUN_UP) * math.cos(WINDOW_AZ), math.sin(SUN_UP), math.cos(SUN_UP) * math.sin(WINDOW_AZ))   # L166


def _normalize3(v):
    n = math.sqrt(v[0] * v[0] + v[1] * v[1] + v[2] * v[2]) or 1   # Vector3.normalize: divideScalar(length() || 1)
    k = 1 / n
    return (v[0] * k, v[1] * k, v[2] * k)


VIEW_DIR = _normalize3(VIEW_DIR_RAW)


def seeded(seed):
    """The seeded Math.random the page's checks use (Park-Miller, 16807)."""
    s = seed

    def rng():
        nonlocal s
        s = (s * 16807) % 2147483647
        return s / 2147483647
    return rng


# three.js's generateUUID draws four Math.random values for every texture, material, geometry, shape and mesh the page
# makes, in between the page's own draws. Replaying them keeps a seed's cubes identical to the page's checks
# (physics-check.mjs seeds Math.random and runs this code with three.js r170). Counts measured on r170.
UUIDS_AT_LOAD = 24          # the frost CanvasTexture, iceMat, cubeGeo, waterMat (L354-381)
UUIDS_PER_MESH = 4          # the cube's Mesh (L437), the puddle Group (L395)
UUIDS_PER_SPILL = 12        # Shape + ShapeGeometry (L391) + the Mesh around it (L396, L399)


def three_uuids(rng, n):
    for _ in range(n):
        rng()


def srgb_to_linear(c):
    """three.js SRGBToLinear: what new THREE.Color(hex) stores in r170's linear working space."""
    return c * 0.0773993808 if c < 0.04045 else (c * 0.9478672986 + 0.0521327014) ** 2.4


def hex_linear(h):
    return (srgb_to_linear((h >> 16 & 255) / 255), srgb_to_linear((h >> 8 & 255) / 255), srgb_to_linear((h & 255) / 255))


def js_hypot(*xs):
    """V8's Math.hypot: scale by the largest value, Kahan-summed squares."""
    mx = 0.0
    for x in xs:
        if abs(x) > mx:
            mx = abs(x)
    if mx == 0:
        return 0.0
    total = comp = 0.0
    for x in xs:
        n = abs(x) / mx
        summand = n * n - comp
        pre = total + summand
        comp = (pre - total) - summand
        total = pre
    return math.sqrt(total) * mx


def u8clamp(x):
    """Storing a number in a Uint8ClampedArray: clamp, then round half to even."""
    if x != x or x <= 0:
        return 0
    if x >= 255:
        return 255
    f = math.floor(x)
    if f + 0.5 < x:
        return f + 1
    if x < f + 0.5:
        return f
    return f if f % 2 == 0 else f + 1


# L326-357: a few octaves of smoothed random bumps, stored as a tangent-space normal map (RGBA bytes).
FROST_N = 256


def frost_normal_map(rng):
    N = FROST_N
    hgt = array("f", bytes(4 * N * N))      # a Float32Array: every += rounds to float32
    for cells, amp in ((8, 1), (24, 0.5), (64, 0.25)):
        grid = [rng() for _ in range((cells + 1) * (cells + 1))]
        c1 = cells + 1
        for y in range(N):
            fy = (y / N) * cells
            iy = math.floor(fy)
            ty = fy - iy
            sy = ty * ty * (3 - 2 * ty)
            r0, r1 = (iy % cells) * c1, ((iy + 1) % cells) * c1
            row = y * N
            for x in range(N):
                fx = (x / N) * cells
                ix = math.floor(fx)
                tx = fx - ix
                sx = tx * tx * (3 - 2 * tx)
                i0, i1 = ix % cells, (ix + 1) % cells
                v = (grid[r0 + i0] * (1 - sx) + grid[r0 + i1] * sx) * (1 - sy) + (grid[r1 + i0] * (1 - sx) + grid[r1 + i1] * sx) * sy
                hgt[row + x] += v * amp
    data = bytearray(N * N * 4)
    for y in range(N):
        for x in range(N):
            dx = (hgt[y * N + (x + 1 + N) % N] - hgt[y * N + (x - 1 + N) % N]) * 2
            dy = (hgt[((y + 1 + N) % N) * N + x] - hgt[((y - 1 + N) % N) * N + x]) * 2
            ln = js_hypot(dx, dy, 1)
            o = (y * N + x) * 4
            data[o] = u8clamp((-dx / ln * 0.5 + 0.5) * 255)
            data[o + 1] = u8clamp((-dy / ln * 0.5 + 0.5) * 255)
            data[o + 2] = u8clamp((1 / ln * 0.5 + 0.5) * 255)
            data[o + 3] = 255
    return data


# L383-392: an irregular spill outline, a circle bent by five random harmonics (72 points, shape space).
def spill_outline(rng, lumpiness):
    harm = []
    for i, k in enumerate((2, 3, 4, 5, 7)):
        a = (lumpiness / (i + 1)) * (0.5 + rng())
        p = rng() * math.pi * 2
        harm.append((k, a, p))
    pts = []
    for i in range(72):
        th = (i / 72) * math.pi * 2
        s = 0
        for k, a, p in harm:
            s = s + a * math.sin(k * th + p)
        r = 1 + s
        pts.append((math.cos(th) * r, math.sin(th) * r))
    three_uuids(rng, UUIDS_PER_SPILL)
    return pts


class Puddle:
    """L394-407: one spill plus two to four stray droplets, the group turned by rot about y and scaled by scale."""
    __slots__ = ("spill", "drops", "rot", "scale", "x", "z", "cos", "sin", "reach")

    def __init__(self, rng):
        three_uuids(rng, UUIDS_PER_MESH)
        self.spill = spill_outline(rng, 0.22)
        self.drops = []
        n = 2 + math.floor(rng() * 3)
        for _ in range(n):
            outline = spill_outline(rng, 0.12)
            a = rng() * math.pi * 2
            r = 1.25 + rng() * 0.45
            s = 0.07 + rng() * 0.12
            self.drops.append((math.cos(a) * r, math.sin(a) * r, s, outline))
        self.rot = rng() * math.pi * 2
        self.scale = 0.001        # L456
        self.x = self.z = 0.0
        self.cos, self.sin = math.cos(self.rot), math.sin(self.rot)
        # Farthest outline point from the centre, in group units: bounds the puddle for the renderer.
        reach = max(math.hypot(px, py) for px, py in self.spill)
        for dx, dz, s, outline in self.drops:
            reach = max(reach, math.hypot(dx, dz) + s * max(math.hypot(px, py) for px, py in outline))
        self.reach = reach

    def world_points(self, scale=None):
        """Every outline point in world x, z (shape (x, y) -> mesh (x, -y) after rotateX(-pi/2), then the group)."""
        k = self.scale if scale is None else scale
        c, s = self.cos, self.sin
        out = []
        for ox, oy, sc, pts in [(0.0, 0.0, 1.0, self.spill)] + [(dx, dz, ds, o) for dx, dz, ds, o in self.drops]:
            for px, py in pts:
                lx, lz = ox + px * sc, oy - py * sc
                # Object3D rotation.y: x' = x cos + z sin, z' = -x sin + z cos
                out.append((self.x + k * (lx * c + lz * s), self.z + k * (-lx * s + lz * c)))
        return out


# ---------- cannon-es pieces the page relies on (ported exactly: the twin compares them) ----------
def quat_from_euler(x, y, z):
    """cannon-es Quaternion.setFromEuler, order XYZ. Returns [x, y, z, w]."""
    c1, c2, c3 = math.cos(x / 2), math.cos(y / 2), math.cos(z / 2)
    s1, s2, s3 = math.sin(x / 2), math.sin(y / 2), math.sin(z / 2)
    return [s1 * c2 * c3 + c1 * s2 * s3, c1 * s2 * c3 - s1 * c2 * s3, c1 * c2 * s3 + s1 * s2 * c3, c1 * c2 * c3 - s1 * s2 * s3]


def quat_vmult(q, x, y, z):
    qx, qy, qz, qw = q
    ix = qw * x + qy * z - qz * y
    iy = qw * y + qz * x - qx * z
    iz = qw * z + qx * y - qy * x
    iw = -qx * x - qy * y - qz * z
    return (ix * qw + iw * -qx + iy * -qz - iz * -qy,
            iy * qw + iw * -qy + iz * -qx - ix * -qz,
            iz * qw + iw * -qz + ix * -qy - iy * -qx)


def quat_mat(q):
    """cannon-es Mat3.setRotationFromQuaternion, row-major."""
    x, y, z, w = q
    x2, y2, z2 = x + x, y + y, z + z
    xx, xy, xz = x * x2, x * y2, x * z2
    yy, yz, zz = y * y2, y * z2, z * z2
    wx, wy, wz = w * x2, w * y2, w * z2
    return [1 - (yy + zz), xy - wz, xz + wy, xy + wz, 1 - (xx + zz), yz - wx, xz - wy, yz + wx, 1 - (xx + yy)]


def box_inertia(ex, ey, ez, mass):
    """cannon-es Box.calculateInertia."""
    return (1.0 / 12.0 * mass * (2 * ey * 2 * ey + 2 * ez * 2 * ez),
            1.0 / 12.0 * mass * (2 * ex * 2 * ex + 2 * ez * 2 * ez),
            1.0 / 12.0 * mass * (2 * ey * 2 * ey + 2 * ex * 2 * ex))


_CORNERS = ((1, 1, 1), (-1, 1, 1), (-1, -1, 1), (-1, -1, -1), (1, -1, -1), (1, 1, -1), (-1, 1, -1), (1, -1, 1))

AWAKE, SLEEPY, SLEEPING = 0, 1, 2


class Body:
    """A dynamic cube body with the cannon-es fields the page touches."""
    __slots__ = ("p", "v", "q", "w", "h", "mass", "inv_mass", "inertia", "inv_inertia", "iw", "pp", "pq", "ip", "iq",
                 "state", "t_sleepy", "wake_after", "mat")

    def __init__(self, s):
        self.h = s / 2
        self.p = [0.0, 0.0, 0.0]
        self.v = [0.0, 0.0, 0.0]
        self.q = [0.0, 0.0, 0.0, 1.0]
        self.w = [0.0, 0.0, 0.0]
        self.mass = 0.9 * s * s * s
        self.iw = [0.0] * 9
        self.state, self.t_sleepy, self.wake_after = AWAKE, 0.0, False
        self.update_mass_properties()
        self.pp, self.pq, self.ip, self.iq = self.p[:], self.q[:], self.p[:], self.q[:]

    def update_mass_properties(self):
        """cannon-es Body.updateMassProperties: the inertia of the body's current world AABB (a cannon-es quirk)."""
        self.inv_mass = 1.0 / self.mass if self.mass > 0 else 0
        h, q, p = self.h, self.q, self.p
        lo = hi = None
        for cx, cy, cz in _CORNERS:
            wx, wy, wz = quat_vmult(q, cx * h, cy * h, cz * h)
            wx, wy, wz = p[0] + wx, p[1] + wy, p[2] + wz
            if lo is None:
                lo, hi = [wx, wy, wz], [wx, wy, wz]
                continue
            if wx > hi[0]:
                hi[0] = wx
            if wy > hi[1]:
                hi[1] = wy
            if wz > hi[2]:
                hi[2] = wz
            if wx < lo[0]:
                lo[0] = wx
            if wy < lo[1]:
                lo[1] = wy
            if wz < lo[2]:
                lo[2] = wz
        I = box_inertia((hi[0] - lo[0]) / 2, (hi[1] - lo[1]) / 2, (hi[2] - lo[2]) / 2, self.mass)
        self.inertia = I
        self.inv_inertia = (1.0 / I[0] if I[0] > 0 else 0, 1.0 / I[1] if I[1] > 0 else 0, 1.0 / I[2] if I[2] > 0 else 0)
        self.update_inertia_world(True)

    def update_inertia_world(self, force=False):
        """invInertiaWorld = R diag(invInertia) R^T, skipped when the inertia is the same on every axis."""
        I = self.inv_inertia
        if I[0] == I[1] and I[1] == I[2] and not force:
            return
        e = quat_mat(self.q)
        a = [I[0] * e[0], I[1] * e[1], I[2] * e[2], I[0] * e[3], I[1] * e[4], I[2] * e[5], I[0] * e[6], I[1] * e[7], I[2] * e[8]]
        b = [e[0], e[3], e[6], e[1], e[4], e[7], e[2], e[5], e[8]]
        self.iw = [a[0] * b[0] + a[1] * b[3] + a[2] * b[6], a[0] * b[1] + a[1] * b[4] + a[2] * b[7], a[0] * b[2] + a[1] * b[5] + a[2] * b[8],
                   a[3] * b[0] + a[4] * b[3] + a[5] * b[6], a[3] * b[1] + a[4] * b[4] + a[5] * b[7], a[3] * b[2] + a[4] * b[5] + a[5] * b[8],
                   a[6] * b[0] + a[7] * b[3] + a[8] * b[6], a[6] * b[1] + a[7] * b[4] + a[8] * b[7], a[6] * b[2] + a[7] * b[5] + a[8] * b[8]]

    def wake_up(self):
        self.state = AWAKE
        self.wake_after = False

    def apply_impulse(self, ix, iy, iz):
        """cannon-es Body.applyImpulse at the centre: only the velocity changes."""
        if self.state == SLEEPING:
            self.wake_up()
        k = self.inv_mass
        self.v[0] += ix * k
        self.v[1] += iy * k
        self.v[2] += iz * k


def clamp(v, lo, hi):
    return max(lo, min(hi, v))     # THREE.MathUtils.clamp


class Cube:
    __slots__ = ("body", "s", "age", "life", "puddle", "last_fit", "size", "k")


# ---------- camera (L110-112, L511-524, L574-578) and the click ray (L493-499) ----------
def cam_dist(aspect):
    tan_half_h = math.tan((FOV / 2) * (math.pi / 180)) * aspect
    return max(CAM_DIST_MIN, (TOP_W / 2 + 0.3) / (0.9 * tan_half_h))


def cam_position(dist, t=None):
    """LOOK + VIEW_DIR * camDist; with t, plus the page's slow sideways drift."""
    x, y, z = LOOK[0] + VIEW_DIR[0] * dist, LOOK[1] + VIEW_DIR[1] * dist, LOOK[2] + VIEW_DIR[2] * dist
    if t is not None:
        x += math.sin(t * DRIFT_RATE) * DRIFT_AMP
    return (x, y, z)


class Camera:
    """three.js PerspectiveCamera(35, aspect) at pos, looking at LOOK (Object3D.lookAt with up = +y)."""

    def __init__(self, pos, aspect):
        self.pos, self.aspect = pos, aspect
        zx, zy, zz = _normalize3((pos[0] - LOOK[0], pos[1] - LOOK[1], pos[2] - LOOK[2]))
        xx, xy, xz = _normalize3((zz, 0.0, -zx))                   # up x z, up = (0, 1, 0)
        self.x = (xx, xy, xz)
        self.y = (zy * xz - zz * xy, zz * xx - zx * xz, zx * xy - zy * xx)
        self.z = (zx, zy, zz)
        self.f = (-zx, -zy, -zz)
        self.tan = math.tan(math.pi / 180 * 0.5 * FOV)

    def ndc(self, p):
        dx, dy, dz = p[0] - self.pos[0], p[1] - self.pos[1], p[2] - self.pos[2]
        cx = dx * self.x[0] + dy * self.x[1] + dz * self.x[2]
        cy = dx * self.y[0] + dy * self.y[1] + dz * self.y[2]
        cz = -(dx * self.z[0] + dy * self.z[1] + dz * self.z[2])
        return (cx / cz / (self.tan * self.aspect), cy / cz / self.tan, cz)

    def ray(self, nx, ny):
        """World direction (normalised) through NDC (nx, ny), as Raycaster.setFromCamera."""
        ax, ay = nx * self.tan * self.aspect, ny * self.tan
        return _normalize3((self.f[0] + self.x[0] * ax + self.y[0] * ay, self.f[1] + self.x[1] * ax + self.y[1] * ay,
                            self.f[2] + self.x[2] * ax + self.y[2] * ay))

    def floor_hit(self, nx, ny):
        """Ray.intersectPlane with the plane y = 0: the point the page drops a clicked cube at, or None."""
        d = self.ray(nx, ny)
        if d[1] == 0:
            return None
        t = -self.pos[1] / d[1]
        if t < 0:
            return None
        return (self.pos[0] + d[0] * t, self.pos[2] + d[2] * t)


def status_text(cubes, puddles):
    """L573."""
    n = len(cubes)
    wet = len(puddles) + sum(1 for c in cubes if c.puddle.scale > 0.06)
    return "%d cube%s \u00b7 %d puddles" % (n, "" if n == 1 else "s", wet)

# ============================================ END PAGE ============================================


# ================================ PHYSICS (a re-implementation) ================================
class World:
    """Cubes in a box: the counter (y = 0) and four walls at x = +-HALF_X, z = +-HALF_Z (L424-428).
    Integration, damping and sleeping follow cannon-es exactly; contacts are this file's own."""

    def __init__(self, gravity=GRAVITY):
        self.bodies = []
        self.gy = gravity
        self.time = 0.0
        self.accumulator = 0.0
        self.last_call = None
        self.steps = 0
        self.bail = True          # False: never cut a frame short on wall time (snapshots and checks)

    def add(self, b):
        self.bodies.append(b)

    def remove(self, b):
        if b in self.bodies:
            self.bodies.remove(b)

    def step(self, dt):
        """world.step(dt): one fixed step."""
        self.internal_step(dt)
        self.time += dt

    def fixed_step(self, dt, since, max_sub=MAX_SUBSTEPS):
        """world.fixedStep(dt, maxSubSteps) given the time since the last call; fills the interpolated pose."""
        if self.last_call is None:
            self.last_call = 0.0
            self.step(dt)
            return 1
        self.accumulator += since
        t0 = time.perf_counter()
        n = 0
        while self.accumulator >= dt and n < max_sub:
            self.internal_step(dt)
            self.accumulator -= dt
            n += 1
            if self.bail and time.perf_counter() - t0 > dt:       # cannon-es bails out when a step takes longer than dt
                break
        self.accumulator = math.fmod(self.accumulator, dt)
        t = self.accumulator / dt
        for b in self.bodies:
            pp, p = b.pp, b.p
            b.ip = [pp[0] + (p[0] - pp[0]) * t, pp[1] + (p[1] - pp[1]) * t, pp[2] + (p[2] - pp[2]) * t]
            b.iq = quat_slerp_normalized(b.pq, b.q, t)
        self.time += since
        return n

    def internal_step(self, dt):
        bodies = self.bodies
        solve_contacts(self, dt)
        ld = math.pow(1.0 - 0.01, dt)          # Body defaults: linearDamping = angularDamping = 0.01
        for b in bodies:
            v, w = b.v, b.w
            v[0] *= ld
            v[1] *= ld
            v[2] *= ld
            w[0] *= ld
            w[1] *= ld
            w[2] *= ld
        gy = self.gy
        for b in bodies:
            integrate(b, dt, gy)
        self.steps += 1
        for b in bodies:                       # Body.sleepTick
            if b.state == SLEEPING:
                continue
            sp = b.v[0] * b.v[0] + b.v[1] * b.v[1] + b.v[2] * b.v[2] + b.w[0] * b.w[0] + b.w[1] * b.w[1] + b.w[2] * b.w[2]
            lim = SLEEP_SPEED ** 2
            if b.state == AWAKE and sp < lim:
                b.state, b.t_sleepy = SLEEPY, self.time
            elif b.state == SLEEPY and sp > lim:
                b.wake_up()
            elif b.state == SLEEPY and self.time - b.t_sleepy > 1:     # sleepTimeLimit = 1
                b.state = SLEEPING
                b.v[:] = [0.0, 0.0, 0.0]
                b.w[:] = [0.0, 0.0, 0.0]
                b.wake_after = False


def integrate(b, dt, gy):
    """cannon-es Body.integrate with the step's force m * g (no torque)."""
    b.pp = b.p[:]
    b.pq = b.q[:]
    if b.state == SLEEPING:
        return
    v, p, q, w = b.v, b.p, b.q, b.w
    imdt = b.inv_mass * dt
    fy = 0 + b.mass * gy
    v[0] += 0.0 * imdt * 1
    v[1] += fy * imdt * 1
    v[2] += 0.0 * imdt * 1
    p[0] += v[0] * dt
    p[1] += v[1] * dt
    p[2] += v[2] * dt
    ax, ay, az = w[0] * 1, w[1] * 1, w[2] * 1
    bx, by, bz, bw = q
    hdt = dt * 0.5
    q[0] = bx + hdt * (ax * bw + ay * bz - az * by)
    q[1] = by + hdt * (ay * bw + az * bx - ax * bz)
    q[2] = bz + hdt * (az * bw + ax * by - ay * bx)
    q[3] = bw + hdt * (-ax * bx - ay * by - az * bz)
    ln = math.sqrt(q[0] * q[0] + q[1] * q[1] + q[2] * q[2] + q[3] * q[3])
    if ln == 0:
        q[:] = [0.0, 0.0, 0.0, 0.0]
    else:
        ln = 1 / ln
        q[0] *= ln
        q[1] *= ln
        q[2] *= ln
        q[3] *= ln
    b.update_inertia_world()


def quat_slerp_normalized(a, b, t):
    """cannon-es Quaternion.slerp, then normalize (World.step's interpolation)."""
    ax, ay, az, aw = a
    bx, by, bz, bw = b
    cosom = ax * bx + ay * by + az * bz + aw * bw
    if cosom < 0.0:
        cosom, bx, by, bz, bw = -cosom, -bx, -by, -bz, -bw
    if 1.0 - cosom > 0.000001:
        omega = math.acos(cosom)
        sinom = math.sin(omega)
        s0, s1 = math.sin((1.0 - t) * omega) / sinom, math.sin(t * omega) / sinom
    else:
        s0, s1 = 1.0 - t, t
    r = [s0 * ax + s1 * bx, s0 * ay + s1 * by, s0 * az + s1 * bz, s0 * aw + s1 * bw]
    n = math.sqrt(r[0] * r[0] + r[1] * r[1] + r[2] * r[2] + r[3] * r[3])
    return [c / n for c in r] if n else r


# The walls and the counter (L424-428): (axis, sign of the normal, plane offset). The normal points into the box.
PLANES = ((1, 1, 0.0), (0, 1, -HALF_X), (0, -1, HALF_X), (2, 1, -HALF_Z), (2, -1, HALF_Z))
SPOOK_K, SPOOK_D = 1e7, 3                 # ContactMaterial defaults: stiffness 1e7, relaxation 3 (contact and friction)
SOLVER_ITERS, SOLVER_TOL = 10, 1e-7       # GSSolver defaults
_SIGNS = ((1, 1, 1), (-1, 1, 1), (-1, -1, 1), (1, -1, 1), (1, 1, -1), (-1, 1, -1), (-1, -1, -1), (1, -1, -1))


def _clip(poly, ox, oy, oz, ax, ay, az, lim):
    """Keep the part of a polygon with (p - o) . a <= lim (Sutherland-Hodgman)."""
    out = []
    n = len(poly)
    for k in range(n):
        p1, p2 = poly[k], poly[(k + 1) % n]
        d1 = (p1[0] - ox) * ax + (p1[1] - oy) * ay + (p1[2] - oz) * az - lim
        d2 = (p2[0] - ox) * ax + (p2[1] - oy) * ay + (p2[2] - oz) * az - lim
        if d1 <= 0:
            out.append(p1)
        if (d1 < 0 < d2) or (d2 < 0 < d1):
            w = d1 / (d1 - d2)
            out.append((p1[0] + (p2[0] - p1[0]) * w, p1[1] + (p2[1] - p1[1]) * w, p1[2] + (p2[2] - p1[2]) * w))
    return out


def _face_contacts(pr, R, hr, n, i, pi, I, hi, out, flip):
    """Reference face of box (pr, axes R, half hr) with outward normal n (axis i); incident box (pi, axes I, half hi).
    Appends (point on A, point on B, normal A->B); flip says the reference box is B."""
    nx, ny, nz = n
    best, j = -1.0, 0
    for k in range(3):
        c = abs(nx * I[k][0] + ny * I[k][1] + nz * I[k][2])
        if c > best:
            best, j = c, k
    sj = -1 if nx * I[j][0] + ny * I[j][1] + nz * I[j][2] > 0 else 1
    cx, cy, cz = pi[0] + sj * hi * I[j][0], pi[1] + sj * hi * I[j][1], pi[2] + sj * hi * I[j][2]
    u, v = I[(j + 1) % 3], I[(j + 2) % 3]
    poly = []
    for su, sv in ((1, 1), (-1, 1), (-1, -1), (1, -1)):
        poly.append((cx + hi * (su * u[0] + sv * v[0]), cy + hi * (su * u[1] + sv * v[1]), cz + hi * (su * u[2] + sv * v[2])))
    for k in ((i + 1) % 3, (i + 2) % 3):
        a = R[k]
        poly = _clip(poly, pr[0], pr[1], pr[2], a[0], a[1], a[2], hr)
        if poly:
            poly = _clip(poly, pr[0], pr[1], pr[2], -a[0], -a[1], -a[2], hr)
        if not poly:
            return
    fx, fy, fz = pr[0] + nx * hr, pr[1] + ny * hr, pr[2] + nz * hr
    pts = []
    for p in poly:
        sep = (p[0] - fx) * nx + (p[1] - fy) * ny + (p[2] - fz) * nz
        if sep <= 1e-6:                       # cannon-es keeps points behind the reference face
            pts.append((sep, p))
    if len(pts) > 4:                          # keep the deepest and three that span the patch
        pts.sort(key=lambda t: t[0])
        keep = [pts[0]]
        p0 = pts[0][1]
        far = max(pts, key=lambda t: (t[1][0] - p0[0]) ** 2 + (t[1][1] - p0[1]) ** 2 + (t[1][2] - p0[2]) ** 2)
        keep.append(far)
        p1 = far[1]
        ex, ey, ez = p1[0] - p0[0], p1[1] - p0[1], p1[2] - p0[2]

        def side(t):
            q = t[1]
            qx, qy, qz = q[0] - p0[0], q[1] - p0[1], q[2] - p0[2]
            return (ey * qz - ez * qy) * nx + (ez * qx - ex * qz) * ny + (ex * qy - ey * qx) * nz
        rest = [t for t in pts if t is not pts[0] and t is not far]
        keep.append(max(rest, key=side))
        keep.append(min(rest, key=side))
        pts = keep
    for sep, p in pts:
        q = (p[0] - nx * sep, p[1] - ny * sep, p[2] - nz * sep)     # projected onto the reference face
        if flip:
            out.append((p, q, (-nx, -ny, -nz)))
        else:
            out.append((q, p, n))


def box_box(pa, A, ha, pb, B, hb):
    """Separating-axis test for two cubes (axes as rows A, B). Returns contacts (point on A, point on B, normal A->B)."""
    dx, dy, dz = pb[0] - pa[0], pb[1] - pa[1], pb[2] - pa[2]
    C = [[A[i][0] * B[j][0] + A[i][1] * B[j][1] + A[i][2] * B[j][2] for j in range(3)] for i in range(3)]
    AC = [[abs(c) + 1e-9 for c in row] for row in C]
    best_a, ia, sa = 1e30, 0, 1
    for i in range(3):
        d = dx * A[i][0] + dy * A[i][1] + dz * A[i][2]
        pen = ha + hb * (AC[i][0] + AC[i][1] + AC[i][2]) - abs(d)
        if pen < 0:
            return ()
        if pen < best_a:
            best_a, ia, sa = pen, i, (1 if d >= 0 else -1)
    best_b, jb, sb = 1e30, 0, 1
    for j in range(3):
        d = dx * B[j][0] + dy * B[j][1] + dz * B[j][2]
        pen = ha * (AC[0][j] + AC[1][j] + AC[2][j]) + hb - abs(d)
        if pen < 0:
            return ()
        if pen < best_b:
            best_b, jb, sb = pen, j, (-1 if d >= 0 else 1)
    hmin = min(ha, hb)
    face_b = best_b < 0.95 * best_a - 0.01 * hmin
    face_pen = best_b if face_b else best_a
    best_e, edge = 1e30, None
    for i in range(3):
        for j in range(3):
            lx = A[i][1] * B[j][2] - A[i][2] * B[j][1]
            ly = A[i][2] * B[j][0] - A[i][0] * B[j][2]
            lz = A[i][0] * B[j][1] - A[i][1] * B[j][0]
            ln = math.sqrt(lx * lx + ly * ly + lz * lz)
            if ln < 1e-5:
                continue
            lx, ly, lz = lx / ln, ly / ln, lz / ln
            d = dx * lx + dy * ly + dz * lz
            ra = ha * (abs(A[0][0] * lx + A[0][1] * ly + A[0][2] * lz) + abs(A[1][0] * lx + A[1][1] * ly + A[1][2] * lz)
                       + abs(A[2][0] * lx + A[2][1] * ly + A[2][2] * lz))
            rb = hb * (abs(B[0][0] * lx + B[0][1] * ly + B[0][2] * lz) + abs(B[1][0] * lx + B[1][1] * ly + B[1][2] * lz)
                       + abs(B[2][0] * lx + B[2][1] * ly + B[2][2] * lz))
            pen = ra + rb - abs(d)
            if pen < 0:
                return ()
            if pen < best_e:
                best_e, edge = pen, (i, j, lx, ly, lz, d)
    out = []
    if edge is not None and best_e < 0.95 * face_pen - 0.01 * hmin:
        i, j, lx, ly, lz, d = edge
        if d < 0:
            lx, ly, lz = -lx, -ly, -lz
        ca, cb = list(pa), list(pb)
        for k in range(3):
            if k != i:
                s = ha if A[k][0] * lx + A[k][1] * ly + A[k][2] * lz > 0 else -ha
                ca = [ca[0] + s * A[k][0], ca[1] + s * A[k][1], ca[2] + s * A[k][2]]
            if k != j:
                s = hb if B[k][0] * lx + B[k][1] * ly + B[k][2] * lz > 0 else -hb
                cb = [cb[0] - s * B[k][0], cb[1] - s * B[k][1], cb[2] - s * B[k][2]]
        ai, bj = A[i], B[j]
        rx, ry, rz = ca[0] - cb[0], ca[1] - cb[1], ca[2] - cb[2]
        b = C[i][j]
        c = ai[0] * rx + ai[1] * ry + ai[2] * rz
        f = bj[0] * rx + bj[1] * ry + bj[2] * rz
        den = 1 - b * b
        s = clamp((b * f - c) / den, -ha, ha)
        t = clamp((f - b * c) / den, -hb, hb)
        out.append(((ca[0] + s * ai[0], ca[1] + s * ai[1], ca[2] + s * ai[2]),
                    (cb[0] + t * bj[0], cb[1] + t * bj[1], cb[2] + t * bj[2]), (lx, ly, lz)))
    elif face_b:
        n = (sb * B[jb][0], sb * B[jb][1], sb * B[jb][2])           # B's face, pointing from B towards A
        _face_contacts(pb, B, hb, n, jb, pa, A, ha, out, True)
    else:
        n = (sa * A[ia][0], sa * A[ia][1], sa * A[ia][2])
        _face_contacts(pa, A, ha, n, ia, pb, B, hb, out, False)
    return out


def solve_contacts(world, dt):
    """Contacts, then cannon-es's GSSolver: SPOOK equations, friction equations first, 10 Gauss-Seidel iterations."""
    bodies = world.bodies
    nb = len(bodies)
    if not nb:
        return 0
    gy = world.gy
    g_len = abs(gy)
    h = dt
    sa = 4.0 / (h * (1 + 4 * SPOOK_D))
    sb = 4.0 * SPOOK_D / (1 + 4 * SPOOK_D)
    seps = 4.0 / (h * h * SPOOK_K * (1 + 4 * SPOOK_D))
    axes, ext, ims, iws = [], [], [], []
    for b in bodies:
        e = quat_mat(b.q)
        axes.append(((e[0], e[3], e[6]), (e[1], e[4], e[7]), (e[2], e[5], e[8])))
        hh = b.h
        ext.append((hh * (abs(e[0]) + abs(e[1]) + abs(e[2])), hh * (abs(e[3]) + abs(e[4]) + abs(e[5])),
                    hh * (abs(e[6]) + abs(e[7]) + abs(e[8]))))
        if b.state == SLEEPING:
            ims.append(0.0)
            iws.append((0.0,) * 9)
        else:
            ims.append(b.inv_mass)
            iws.append(b.iw)
    contacts = []          # (i or -1 for a plane, j, ri, rj, n, g, friction, restitution)
    for j, b in enumerate(bodies):
        if b.state == SLEEPING:
            continue
        p, ex, ax = b.p, ext[j], axes[j]
        for axis, sgn, off in PLANES:
            if sgn * (p[axis] - off) - ex[axis] > 0:
                continue
            hh = b.h
            for s0, s1, s2 in _SIGNS:
                rx = hh * (s0 * ax[0][0] + s1 * ax[1][0] + s2 * ax[2][0])
                ry = hh * (s0 * ax[0][1] + s1 * ax[1][1] + s2 * ax[2][1])
                rz = hh * (s0 * ax[0][2] + s1 * ax[1][2] + s2 * ax[2][2])
                depth = sgn * ((p[0] + rx, p[1] + ry, p[2] + rz)[axis] - off)
                if depth <= 0.0:
                    n = [0.0, 0.0, 0.0]
                    n[axis] = float(sgn)
                    contacts.append((-1, j, None, (rx, ry, rz), tuple(n), depth, ICE_FLOOR[0], ICE_FLOOR[1]))
    order = sorted(range(nb), key=lambda k: bodies[k].p[0] - ext[k][0])
    for oi, i in enumerate(order):
        bi = bodies[i]
        pi, ei = bi.p, ext[i]
        xmax = pi[0] + ei[0]
        for j in order[oi + 1:]:
            bj = bodies[j]
            pj, ej = bj.p, ext[j]
            if pj[0] - ej[0] > xmax:
                break
            if bi.state == SLEEPING and bj.state == SLEEPING:
                continue
            if abs(pj[1] - pi[1]) > ei[1] + ej[1] or abs(pj[2] - pi[2]) > ei[2] + ej[2]:
                continue
            dx, dy, dz = pj[0] - pi[0], pj[1] - pi[1], pj[2] - pi[2]
            rr = (bi.h + bj.h) * 1.7320508075688772
            if dx * dx + dy * dy + dz * dz > rr * rr:
                continue
            found = box_box(pi, axes[i], bi.h, pj, axes[j], bj.h)
            if not found:
                continue
            for qa, qb, n in found:
                g = n[0] * (qb[0] - qa[0]) + n[1] * (qb[1] - qa[1]) + n[2] * (qb[2] - qa[2])
                contacts.append((i, j, (qa[0] - pi[0], qa[1] - pi[1], qa[2] - pi[2]), (qb[0] - pj[0], qb[1] - pj[1], qb[2] - pj[2]),
                                 n, g, ICE_ICE[0], ICE_ICE[1]))
            lim2 = 2 * SLEEP_SPEED ** 2                  # a moving body wakes a sleeping one it touches
            for x, y in ((bi, bj), (bj, bi)):
                if x.state == SLEEPING and y.state == AWAKE:
                    sp = y.v[0] ** 2 + y.v[1] ** 2 + y.v[2] ** 2 + y.w[0] ** 2 + y.w[1] ** 2 + y.w[2] ** 2
                    if sp >= lim2:
                        x.wake_after = True
    for b in bodies:
        if b.wake_after:
            b.wake_up()
    if not contacts:
        return 0
    frictions, normals = [], []
    for i, j, ri, rj, n, g, mu, rest in contacts:
        bj = bodies[j]
        vj, wj, mj, iwj = bj.v, bj.w, ims[j], iws[j]
        gfj = ims[j] * bj.mass * gy                    # (invMassSolve * force).y for body j
        if i < 0:
            vi = wi = (0.0, 0.0, 0.0)
            ri = (0.0, 0.0, 0.0)
            mi, iwi, gfi = 0.0, None, 0.0
            red = 1 / bj.inv_mass
        else:
            bi = bodies[i]
            vi, wi, mi, iwi = bi.v, bi.w, ims[i], iws[i]
            gfi = ims[i] * bi.mass * gy
            red = bi.inv_mass + bj.inv_mass
            red = 1 / red if red > 0 else red
        nx, ny, nz = n
        # Vec3.tangents: n x (1,0,0) or n x (0,1,0), not normalised (as in cannon-es), then n x t1
        if abs(nx) < 0.9:
            t1 = (0.0, nz, -ny)
        else:
            t1 = (-nz, 0.0, nx)
        t2 =(ny * t1[2] - nz * t1[1], nz * t1[0] - nx * t1[2], nx * t1[1] - ny * t1[0])
        slip = mu * g_len * red
        for d, is_contact in ((t1, False), (t2, False), (n, True)):
            dx_, dy_, dz_ = d
            rax, ray, raz = ri[1] * dz_ - ri[2] * dy_, ri[2] * dx_ - ri[0] * dz_, ri[0] * dy_ - ri[1] * dx_
            rbx, rby, rbz = rj[1] * dz_ - rj[2] * dy_, rj[2] * dx_ - rj[0] * dz_, rj[0] * dy_ - rj[1] * dx_
            if is_contact:
                e1 = rest + 1
                gw = e1 * (vj[0] * dx_ + vj[1] * dy_ + vj[2] * dz_) - e1 * (vi[0] * dx_ + vi[1] * dy_ + vi[2] * dz_) \
                    + (wj[0] * rbx + wj[1] * rby + wj[2] * rbz) - (wi[0] * rax + wi[1] * ray + wi[2] * raz)
            else:
                gw = (vj[0] * dx_ + vj[1] * dy_ + vj[2] * dz_) - (vi[0] * dx_ + vi[1] * dy_ + vi[2] * dz_) \
                    + (wj[0] * rbx + wj[1] * rby + wj[2] * rbz) - (wi[0] * rax + wi[1] * ray + wi[2] * raz)
            gimf = -dy_ * gfi + dy_ * gfj
            B = (-g * sa - gw * sb - h * gimf) if is_contact else (-gw * sb - h * gimf)
            mbx = iwj[0] * rbx + iwj[1] * rby + iwj[2] * rbz
            mby = iwj[3] * rbx + iwj[4] * rby + iwj[5] * rbz
            mbz = iwj[6] * rbx + iwj[7] * rby + iwj[8] * rbz
            C = mi + mj + (mbx * rbx + mby * rby + mbz * rbz) + seps
            lo, hi = (0.0, 1e6) if is_contact else (-slip, slip)
            if i < 0:
                eq = (0, 6 * j, dx_, dy_, dz_, rbx, rby, rbz, mj * dx_, mj * dy_, mj * dz_, mbx, mby, mbz, None, B, lo, hi)
            else:
                max_ = iwi[0] * rax + iwi[1] * ray + iwi[2] * raz
                may = iwi[3] * rax + iwi[4] * ray + iwi[5] * raz
                maz = iwi[6] * rax + iwi[7] * ray + iwi[8] * raz
                C += max_ * rax + may * ray + maz * raz
                eq = (1, 6 * j, dx_, dy_, dz_, rbx, rby, rbz, mj * dx_, mj * dy_, mj * dz_, mbx, mby, mbz, None, B, lo, hi,
                      6 * i, -dx_, -dy_, -dz_, -rax, -ray, -raz, -mi * dx_, -mi * dy_, -mi * dz_, -max_, -may, -maz)
            eq = eq[:14] + (1.0 / C,) + eq[15:]
            (normals if is_contact else frictions).append(eq)
    eqs = frictions + normals
    neq = len(eqs)
    VL = [0.0] * (6 * nb)
    lam = [0.0] * neq
    eps = seps
    for _ in range(SOLVER_ITERS):
        tot = 0.0
        for k in range(neq):
            e = eqs[k]
            j = e[1]
            if e[0] == 0:
                _, j, b0, b1, b2, b3, b4, b5, m0, m1, m2, m3, m4, m5, ic, B, lo, hi = e
                gw = b0 * VL[j] + b1 * VL[j + 1] + b2 * VL[j + 2] + b3 * VL[j + 3] + b4 * VL[j + 4] + b5 * VL[j + 5]
            else:
                (_, j, b0, b1, b2, b3, b4, b5, m0, m1, m2, m3, m4, m5, ic, B, lo, hi,
                 i, a0, a1, a2, a3, a4, a5, n0, n1, n2, n3, n4, n5) = e
                gw = (b0 * VL[j] + b1 * VL[j + 1] + b2 * VL[j + 2] + b3 * VL[j + 3] + b4 * VL[j + 4] + b5 * VL[j + 5]
                      + a0 * VL[i] + a1 * VL[i + 1] + a2 * VL[i + 2] + a3 * VL[i + 3] + a4 * VL[i + 4] + a5 * VL[i + 5])
            lk = lam[k]
            dl = ic * (B - gw - eps * lk)
            if lk + dl < lo:
                dl = lo - lk
            elif lk + dl > hi:
                dl = hi - lk
            lam[k] = lk + dl
            tot += dl if dl > 0 else -dl
            VL[j] += m0 * dl
            VL[j + 1] += m1 * dl
            VL[j + 2] += m2 * dl
            VL[j + 3] += m3 * dl
            VL[j + 4] += m4 * dl
            VL[j + 5] += m5 * dl
            if e[0]:
                VL[i] += n0 * dl
                VL[i + 1] += n1 * dl
                VL[i + 2] += n2 * dl
                VL[i + 3] += n3 * dl
                VL[i + 4] += n4 * dl
                VL[i + 5] += n5 * dl
        if tot * tot < SOLVER_TOL * SOLVER_TOL:
            break
    for k, b in enumerate(bodies):
        o = 6 * k
        b.v[0] += VL[o]
        b.v[1] += VL[o + 1]
        b.v[2] += VL[o + 2]
        b.w[0] += VL[o + 3]
        b.w[1] += VL[o + 4]
        b.w[2] += VL[o + 5]
    return neq

# ============================================ END PHYSICS ============================================


# ---------- the scene: the page's drop, remove, shake, clear and loop (L434-468, L500-507, L527-580) ----------
class Scene:
    def __init__(self, seed, gravity=GRAVITY, initial=True):
        self.seed = seed
        self.rng = seeded(seed)
        self.frost = frost_normal_map(self.rng)     # built at load, before any cube, as on the page (L369)
        three_uuids(self.rng, UUIDS_AT_LOAD)
        self.world = World(gravity)
        self.cubes, self.puddles = [], []
        self.timers = []                           # [due, order, x-or-None, z-or-None]: the page's setTimeout drops
        self.now = 0.0                             # timer clock
        self.t = 0.0                               # the loop's t (L529)
        self.dropped = 0
        self.order = 0
        if initial:
            self.drop_random(INITIAL_DROPS, INITIAL_GAP)

    def drop_cube(self, x, z):
        """L434-459."""
        rng = self.rng
        if len(self.cubes) >= MAX_CUBES:
            self.remove_cube(self.cubes[0])
        s = SIZE * (0.85 + rng() * 0.3)
        three_uuids(rng, UUIDS_PER_MESH)
        b = Body(s)
        b.p = [clamp(x, -HALF_X + s, HALF_X - s), 2.2 + rng() * 1.2, clamp(z, -HALF_Z + s, HALF_Z - s)]
        ex = rng() * 6.28
        ey = rng() * 6.28
        ez = rng() * 6.28
        b.q = quat_from_euler(ex, ey, ez)
        wx = (rng() - 0.5) * 6
        wy = (rng() - 0.5) * 6
        wz = (rng() - 0.5) * 6
        b.w = [wx, wy, wz]
        b.pp, b.ip, b.pq, b.iq = b.p[:], b.p[:], b.q[:], b.q[:]
        self.world.add(b)
        pud = Puddle(rng)
        c = Cube()
        c.body, c.s, c.age, c.life, c.puddle, c.last_fit, c.size, c.k = b, s, 0.0, 45 + rng() * 30, pud, 0.0, s, self.dropped
        self.dropped += 1
        self.cubes.append(c)
        return c

    def remove_cube(self, c):
        """L460-465: the puddle stays behind and dries up on its own."""
        self.world.remove(c.body)
        self.cubes.remove(c)
        self.puddles.append([c.puddle, 0.0, c.puddle.scale])

    def drop_random(self, n, gap=180):
        """L466-468: one drop every gap ms; each draws its x and z when it fires."""
        for i in range(n):
            self.timers.append([self.now + i * gap / 1000, self.order])
            self.order += 1

    def fire_timers(self):
        due = sorted((t for t in self.timers if t[0] <= self.now + 1e-12), key=lambda t: (t[0], t[1]))
        for t in due:
            self.timers.remove(t)
            x = (self.rng() - 0.5) * 2.4
            z = (self.rng() - 0.5) * 1.6
            self.drop_cube(x, z)

    def shake(self):
        """L501-506."""
        for c in self.cubes:
            b = c.body
            b.wake_up()
            ix = (self.rng() - 0.5) * 1.2
            iy = 2.2 + self.rng()
            iz = (self.rng() - 0.5) * 1.2
            m = b.mass
            b.apply_impulse(ix * m, iy * m, iz * m)

    def clear(self):
        """L507."""
        while self.cubes:
            self.remove_cube(self.cubes[0])

    def frame(self, dt_raw, physics=None):
        """One animation frame (L530-573). physics(scene) replaces world.fixedStep when given (the twin's script)."""
        self.now += dt_raw
        self.fire_timers()
        dt = min(dt_raw, DT_MAX)
        self.t += dt
        if physics is None:
            self.world.fixed_step(FIXED_DT, dt_raw)
        else:
            physics(self)
        cubes = self.cubes
        for i in range(len(cubes) - 1, -1, -1):
            c = cubes[i]
            c.age += dt
            m = min(c.age / c.life, 1)
            k = 1 - 0.78 * math.pow(m, 1.35)
            size = c.s * k
            c.size = size
            b = c.body
            if c.age - c.last_fit > REFIT_EVERY:
                b.h = size / 2
                b.mass = 0.9 * size * size * size
                b.update_mass_properties()
                b.wake_up()
                c.last_fit = c.age
            p = b.ip
            resting = p[1] < size * 0.9
            c.puddle.x = p[0]
            c.puddle.z = p[2]
            if resting:
                c.puddle.scale = max(c.puddle.scale, 0.05 + c.s * 1.15 * m)
            if m >= 1:
                self.remove_cube(c)
        pud = self.puddles
        for i in range(len(pud) - 1, -1, -1):
            p = pud[i]
            p[1] += dt / FADE_TIME
            p[0].scale = max(0.001, p[2] * (1 - p[1]))
            if p[1] >= 1:
                pud.pop(i)

    def status(self):
        return status_text(self.cubes, self.puddles)



# ============================== LOOK (the renderer: an approximation, not a port) ==============================
# three.js renders with WebGL: physical materials, transmission, an HDR environment and shadow maps. This draws the
# same scene per pixel with the page's numbers (materials L217-381, light L163-196, tone mapping L101-102, CSS
# vignette L47) and these simplifications: no refraction offset or blur behind the ice; the walnut and tile photos
# reduced to 1D profiles (no grain, no normal or roughness maps); the HDR light as a 32x16 table plus six-axis
# irradiance; shadows by one sun ray per pixel instead of a shadow map; stool legs and foot rings as lines.

# Baked once from the page's own textures (ThreeJSIceStack/textures), so this file needs nothing else at run time.
# ROOM: brown_photostudio_04_4k.jpg (the room you see, L150-155), the part below the horizon down to 68 degrees,
# averaged into 540x102 cells (1.5 per degree; azimuth all round x depression), in linear light, then stored as luma per
# cell and two chroma bytes per 2x2 cells (BT.601), each row delta-coded, zlib + base64. room_table() unpacks it.
ROOM_W, ROOM_H, ROOM_DEP = 540, 102, 68
ROOM_B64 = (
    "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"
)
# ENV: brown_photostudio_04_1k.hdr.b64.txt (the light, L120-136) decoded as RGBELoader does, averaged into 32x16
# cells by solid angle; one byte per channel, value = 2 ** (byte / 12 - 10).
ENV_W, ENV_H = 32, 16
ENV_B64 = (
    "cnFwcnFwcnFwcXFwcXFwcXFwcXFwcnFwcnFwcnFxcnFxcnJxcnJxcnJxcnFxcnFxc3Jxc3Jyc3NydHNydHNydHNyc3Nyc3Nyc3Jyc3JxcnFxcnFx"
    "cnJxcnFxcnJxcnFxcXBvcG9vcG9vcG9vcG9vcG9vcHBvcHBvcXBwcnFwcnJxc3Jxc3NydHNydHRzdXRzdXRzdXRzdXR0dXV0dXV0dXR0dXRzdHNz"
    "dHNyc3Nyc3JycnJxcnJxcnFxcnFwcXBwcG9ucG9ub25ub25ucG9ucG9vcHBvcXFwcnFwcnFwcnFxc3NydXRzdXV0d3Z1d3d2eHd2eHd2d3d2d3Z2"
    "d3Z1dnZ1dXV0dXRzdHRzdHNzdHNyc3JycnFxcnFwcXBwcG9vbm1tbW1sbWxsbm1sb25ucG9vcXFwcnFwcnJxcnJxcnJxdHNydnV0d3d2eXh3enl4"
    "e3p5e3t6e3p6eXl4eHd3d3Z1dnV1dXR0dXR0dXR0dXRzdHNzc3JycnFxcHBvb29ubWxrbGtqbGtqbGtqbWxrbW1sbm1tb29ucHBvcXBvcXBwcnJx"
    "dXV0eHd3enp5fHx7fn59f359fn59e3t6eHd2dXV0dXV0dHRzdXV0dnV1dnV1dXV0dHNzcnFxcG9vbm1ta2lpaWhnaWhnamhnaWhnamloaGdmZ2Zl"
    "aWhna2ppbWxrb25tcnFwdnV0enp5fn59fn59e3p5eHh3dnV0b29ucHBvc3Jyd3Z2d3Z1dnZ1dnV1dXV0c3JycHBvbm1tbGtqaWdlbGtqbWxrbmxr"
    "a2lnamhmaWdlaGZlZ2ZkZWNhaWdmbGtqb25tdHNyd3Z1dXRzgIKFiY6TjZGWh4qPcnFwc3JxeXl5gICAf35/eXh4cXBvcXBwb29ubWxsamlpZ2Zl"
    "a2lnbGtqbWxrbm1sa2pobWxramloamloaWhnZmVkaGdnbGtqb25udHNzd3Z2dXRzg4WHiI2SiIySgISIcnJwc3Nye3x8hoeIhIWHg4OEd3d3cnFx"
    "bGxsbm5uamloYmBfaWdma2ppbGtrbm1samloa2pqaWhnZ2ZlZ2ZmZmZmZ2dmZmVka2tqcnFxdHNydHNzgYGBfn9+fX5+e3p6cnFwc3JyfHx9jY6O"
    "jo6Pjo6Pf3+AcXFxa2ppaWhnYmJgY2JhYV9eZ2Zla2pqbWxsaWhoaWlpX19dT09NSUhKTEtNYWBgYWBgYF1cZl1Wcm1reHd3hoWFjY6Oj5CRh4iI"
    "b25tcG9uenp7j4+PioqLgYGCc3NzdXR0aWhoYl9dX1xZYV9fYF5dYV9eYV9eZGNjZWNjZGNjXl1cVFJSV1VVX15cZGJgZmRjYmFgbm1tfHp5iYeG"
    "iomJdnV0bWtqamlnZ2VkZmVkZGNiZ2Vkbm1senl4enl5cXBvZWNiW1dUXFlWYF5dY2FgYmBgY2FgY2FhY2JhY2FhY2FhY2JhZWNjZWNiZ2Zlamlp"
    "bWxsb25vdXR0jIuKkpGRkpGRlZSUb29vaGdmZ2ZlaGZmbm1td3Z2d3Z2cG9vbGpqaGdmZWRjZGJiY2FhY2FhY2FgY2FgZGJiZGJhZWRjZmRkZmRk"
    "Z2VlZ2VlaWhoa2pqbGtrbWxsb25uc3NzhoWEjo2Ni4uLc3Nza2pqamlpa2ppbGpqbGtra2pqa2lpaWhoaGZmZmVkZWRjZWNiZGJhYmFgZGJhY2Fg"
    "ZGJhZmVkZmRkZ2ZlaGdmaGdnaWdnamlpampqa2pqbm1tbm1ubm5uc3NzdHNzbWxsa2tramlpamlpaWhoaWdnaWhnaWhoaGdnZmRkZ2VkZmRjZGNi"
    "ZWRkZmRkZ2ZlZ2ZmZ2ZmZ2ZmZ2VlZmRkZ2VlaGdmaGdnaWhoamlpa2pqa2pqa2pqa2tra2pqa2prbGxsamlpaWhoaWhoaGdnZ2ZmaGZmZ2ZmZmVl"
    "Z2ZlZ2ZlZ2VlZmRkaGdnaWhoaGdmZ2ZmaGdnaWhoZ2ZmaGdmZ2VlZ2ZmZ2ZmZ2ZmaGdnaGZmZ2ZmaGdnaGdnaWhoamlpaWhoamlpZ2ZmZmRkZ2Zm"
    "Z2ZlZ2VlaGdnaGdnaGZmaGdnaGdnaGdm"
)
# The same HDR integrated against cos on six axes, divided by pi: the diffuse light a white surface facing each way gets.
IRR = {"+x": (1.1710, 1.1896, 1.2374), "-x": (0.5100, 0.4816, 0.4671), "+y": (0.7933, 0.7760, 0.7643), "-y": (0.6694, 0.6361, 0.6272), "+z": (1.0992, 1.1081, 1.1420), "-z": (0.4618, 0.4320, 0.4130)}
# plank_flooring_04_diff_2k.jpg: the colour of each of 512 columns across one repeat (sRGB bytes; the strips and
# the dark joints between them). long_white_tiles_diff_2k.jpg: brightness of 128 columns and 128 rows against the
# mean (byte / 128), so tile = TILE_MEAN x column x row; v runs up the face.
PLANK_PROFILE_B64 = (
    "MRsQQyMWQiMWRCYaRCcbRCcbRCcbRScbRScbRScbRScbRCYbRCYbQyYbQiUbQiUaQyYbQyYbQyYbQiYbQiUaQiUaQiYZKhsSGBEKQygWVDIdUzAb"
    "UzAaUzAaVDAaUzAaUS8aTi0ZTSwZTCsZSyoZSikYSSkYSSkYRygYSCgXSCgXRycXRicXRCUXRCUWQSUXHxYPKBgNSCoYRScYRCcYQyYXQiYXQiYX"
    "QyYXRCYXQyYWQyUWQiUWQiUWQiYWQyYWRCYWQiYWQSUWQiUWQiUWQyYVRicVSCkXLh4UGRAJPCETQiQVQiQVQSMVQSMVQCIVPyIUPiEUPiIUPiIU"
    "PiEUPiEUPSEUPSAUPCAUPCAUPCAVPCAVPCAVPSEVPSEVPSEVLxwTFQ8IQicUTS0YTCsWTy0WUS8XUS8XUS8XUS8XUS8XUi8XUS4XUi4WUi8XUi8X"
    "US8XUi8YUzEYUzAYVDAYVDEYVDAXUi8XTi8ZIRcPJBcOQycXRScXRSYWRCYWRCYWRScWRSYWRCYWQyUWQiUWQiQWQiQWQiQWQiQWQyUWQyUWQyUW"
    "RCYWRSYWRCYXQyUWQiUWLx4UHxUNQSUUSSkYSSgXSikXSSkYSCgXSCgXSSgXSSgXSCgXSCcXSCgXSCgXSCgXSCgXSCgXSCgYSCgXSSgXSSgXSikY"
    "SikXPyUWFxEKLxoQPCIXPCEWPiIWPyMXQiUXQiYYQiYYQSYYQSUYQSUXQiUXQiUXQSQXQSUXQiUXQiUXQiUXQiUXQyUXQyUXQiUXQSUXKhsSKhkN"
    "QyYWRScXRicXRigXRSgXRSgXRScXRSgXRSgXRSgXRSgXRSgXRSgXRSgYRSgYRSgYRSgYRigYRigYRigYRigYRSgYPCQXGhMLNB4RRykYRygYRigY"
    "RigYRigYRScYRCcYRCcXRScYRScYRScYRScYRScXRCcYRScXRCcXRScXRScXRygXRygXRygXSCkYKBkQHhIJPiEUQCMWQCMWPyMWPyMWPyQWPyMW"
    "PyQWPyMWPyMWPyMWQCMWQCQWQSQWQSQWQSQWQSUWQiUXQSQXQSQXQSQXQSQWOCEWGBILMRsQQyMWQiMWQiMWQSMWQiMWQSIWQSIWQSIWQCIWQCEW"
    "QCEWQCIWQSIWQiIWQiIWQSIWQSEWQSEWQiIWQyIWQyIWOyAVFxAKLhoNTi0YTCsYTSwXTy0YUS4YUS4YUi8YUi8YUS4YUi8YUi8YUi8YUy8YUS4Y"
    "Ui8YVDAZVTEZVjIZVDEZUS4YUS4YTS0ZKBoQGxIKOB8VOSAXOSAXOiEXOSAXOSAXOSAXOCAXOSAXOiEXOiEXOyEXOyIXOiEXOSAWOB8WOB8WOB8W"
    "Nx4WNh4WNh4WNx8XLBoTEg0IKhYNPSAWPCAWOx8WOh8WOh8WOx8WOh4WOh4WOR4WOR4WOR4WOR4XOR4WOR4WOR4WOR4WOh4XOR4XOR4WOh4WOx4W"
    "Nx0UGBELIxQLRCUXQyQXQyQXQyUXQyUXQyUXQyYYQiUYQyUYQyUXRCUXRCUXQyUXQiQXQiQXQiQXQiUXQyUXQyUXQyUXQyQWQiUXHBQOJhcNPSMZ"
    "OiIYOiEYOSAXOSAXOSAXOiEXOSAXOSAXOCAXOB8XOB8XOCAXOSAXOSAXOSAXOiEXOyEYOyEYOyEYOyEYOyIYJBgRFQ4IRysXTi8bTS4bTS4bTS4b"
    "TS4bTS4bTi8bTS4bTS4bTS4bTC4bTS8bTS8bTS4bTS4bTC0aSisZSCoZSSsZSSsaSy0aTTAdGRMNJxcOPiQYPiQYPiQYPyQYPiQYPiQYPiQYPiQY"
    "PSQYPSMYPSMYPSMYPSMYPSMYPiQYPyUYQSUZQCUZQCUZQCUZQSYZQCYaKBsUGxMMPyUXQScaQSYaQSYaQCYZQCYZQCYZQCYZQSYZQSYZQSYZQSYZ"
    "QSYaQSYaQicaQicaQycaRCgaRCgaRSkaRSkaSSwbNSMXFw8ISSkXTSwbTCwbTCwaTCwbSysbTS0bTi4cTSwbTi0cTi4cTi4cTi4cTi4cTi0cTS0c"
    "TCwcSiscSSscSSsdSSsdRigaOCEWFxIM"
)
TILE_U_B64 = (
    "jWt+jo1eho2MX4eNjGOHjIxdiI2NXYqNi16LjYdfjY2DZI2Mf2qNjXVyjo5seo2OZIGOjWCIjYxdjI2IYYyMgGmNjXdzjIxqgIyMYoiMjF2LjIlg"
    "jIyFYY2Og2WOjnlqj491co+PbHiPj2aAjo5hho6OWoyOi1+NjYNljY13cY0="
)
TILE_V_B64 = (
    "h4WDgYCBgYOGiIZSiYiGhIKBgYKDhoiBV4iIhYKBgIGBg4WHe2CIh4SCgYCAgYOFh3VmiIeEgoCAgIGChYdtcYeFg4GAf4CBg4WGZHiGhYOBgICA"
    "gYOFhV+ChYOBgYCAgIKEhoRchoaEgoCAgICBgoJqcI2KhoOBgYKDhoiHUoc="
)
# The two photos' mean linear colours (the stool tint multiplies the walnut, L294-299).
PLANK_MEAN = (0.0549, 0.0190, 0.0086)
TILE_MEAN = (0.6193, 0.5820, 0.4846)


def room_table():
    """ROOM_B64 back to RGB bytes, ROOM_W x ROOM_H x 3."""
    raw = zlib.decompress(base64.b64decode("".join(ROOM_B64)))
    W, H = ROOM_W, ROOM_H
    buf = bytearray(raw)
    for k in range(len(buf)):                  # undo the row deltas (luma rows, then chroma rows, all W wide)
        if k % W:
            buf[k] = (buf[k] + buf[k - 1]) & 255
    Y, C = buf[:W * H], buf[W * H:]
    out = bytearray(W * H * 3)
    for j in range(H):
        for i in range(W):
            o = (j // 2) * W + (i // 2) * 2
            y, cb, cr = Y[j * W + i], C[o] - 128, C[o + 1] - 128
            r, g, b = y + 1.402 * cr, y - 0.344136 * cb - 0.714136 * cr, y + 1.772 * cb
            k = (j * W + i) * 3
            out[k] = 0 if r < 0 else (255 if r > 255 else int(r + 0.5))
            out[k + 1] = 0 if g < 0 else (255 if g > 255 else int(g + 0.5))
            out[k + 2] = 0 if b < 0 else (255 if b > 255 else int(b + 0.5))
    return bytes(out)


ROOM = room_table()
ENV = [2.0 ** (c / 12 - 10) for c in base64.b64decode(ENV_B64)]
SKY_CENTRE_Y = FLOOR_Y + EYE              # L154: the skybox sits with its floor on the kitchen floor
SKY_FLAT = -EYE * 3 / 2 / SKY_RADIUS      # GroundedSkybox flattens directions below this y into the floor
SUN_LIN = hex_linear(SUN_COLOR)
SUN_RGB = (SUN_LIN[0] * SUN_INTENSITY, SUN_LIN[1] * SUN_INTENSITY, SUN_LIN[2] * SUN_INTENSITY)
ICE_ATT = hex_linear(ICE["attenuation"])
STOOL_ALBEDO = tuple(m * t for m, t in zip(PLANK_MEAN, hex_linear(STOOL_TINT)))   # L294-299: the walnut map x tint
SHADOW_ALPHA = 0.35 * SHADOW_INTENSITY    # L157 ShadowMaterial opacity 0.35 x shadow.intensity 0.45 in full shadow
VIGNETTE = (60, 45, 30, 0.22)             # L21 --shade rgba(60, 45, 30, .22), L47: at the edge of an ellipse 75% x 70%
                                          # at 50% 48%, clear (L20) out to 55%
WORKTOP = ((-TOP_W / 2, -TOP_T, -TOP_D / 2), (TOP_W / 2, 0.0, TOP_D / 2))
BASE = ((-BASE_W / 2, FLOOR_Y, -BASE_D / 2), (BASE_W / 2, -TOP_T, BASE_D / 2))
PUDDLE_X, PUDDLE_Z = TOP_W / 2 - EDGE_R, TOP_D / 2 - EDGE_R      # L484-489: the clipping planes
F0_ICE = ((ICE["ior"] - 1) / (ICE["ior"] + 1)) ** 2
F0_WATER = ((WATER["ior"] - 1) / (WATER["ior"] + 1)) ** 2
GLINT_A2 = (ICE["roughness"] ** 2) ** 2


def room_srgb(dx, dy, dz):
    """The room photo (sRGB 0-255) seen in direction (dx, dy, dz) from the skybox centre, dy < 0; bilinear."""
    ln = math.sqrt(dx * dx + dy * dy + dz * dz)
    s = -dy / ln
    r = math.asin(s if s < 1 else 1.0) * (180 / math.pi / ROOM_DEP) * ROOM_H - 0.5
    c = (math.atan2(dz, dx) / (2 * math.pi) + 0.5) * ROOM_W - 0.5
    r0, c0 = math.floor(r), math.floor(c)
    fr, fc = r - r0, c - c0
    ra, rb = min(max(r0, 0), ROOM_H - 1), min(max(r0 + 1, 0), ROOM_H - 1)
    ca, cb = c0 % ROOM_W, (c0 + 1) % ROOM_W
    a, b, cc, d = (ra * ROOM_W + ca) * 3, (ra * ROOM_W + cb) * 3, (rb * ROOM_W + ca) * 3, (rb * ROOM_W + cb) * 3
    w0, w1, w2, w3 = (1 - fc) * (1 - fr), fc * (1 - fr), (1 - fc) * fr, fc * fr
    R = ROOM
    return (R[a] * w0 + R[b] * w1 + R[cc] * w2 + R[d] * w3, R[a + 1] * w0 + R[b + 1] * w1 + R[cc + 1] * w2 + R[d + 1] * w3,
            R[a + 2] * w0 + R[b + 2] * w1 + R[cc + 2] * w2 + R[d + 2] * w3)


def env(dx, dy, dz):
    """The HDR's radiance (linear) in direction (dx, dy, dz); bilinear over the 32x16 table."""
    ln = math.sqrt(dx * dx + dy * dy + dz * dz)
    y = dy / ln
    r = math.acos(y if -1 < y < 1 else (1.0 if y >= 1 else -1.0)) / math.pi * ENV_H - 0.5
    c = (math.atan2(dz, dx) / (2 * math.pi) + 0.5) * ENV_W - 0.5
    r0, c0 = math.floor(r), math.floor(c)
    fr, fc = r - r0, c - c0
    ra, rb = min(max(r0, 0), ENV_H - 1), min(max(r0 + 1, 0), ENV_H - 1)
    ca, cb = c0 % ENV_W, (c0 + 1) % ENV_W
    a, b, cc, d = (ra * ENV_W + ca) * 3, (ra * ENV_W + cb) * 3, (rb * ENV_W + ca) * 3, (rb * ENV_W + cb) * 3
    w0, w1, w2, w3 = (1 - fc) * (1 - fr), fc * (1 - fr), (1 - fc) * fr, fc * fr
    E = ENV
    return (E[a] * w0 + E[b] * w1 + E[cc] * w2 + E[d] * w3, E[a + 1] * w0 + E[b + 1] * w1 + E[cc + 1] * w2 + E[d + 1] * w3,
            E[a + 2] * w0 + E[b + 2] * w1 + E[cc + 2] * w2 + E[d + 2] * w3)


def irradiance(nx, ny, nz):
    """Diffuse light from the HDR for a unit normal: the six baked axes weighted by the normal's squared components."""
    X = IRR["+x"] if nx > 0 else IRR["-x"]
    Y = IRR["+y"] if ny > 0 else IRR["-y"]
    Z = IRR["+z"] if nz > 0 else IRR["-z"]
    a, b, c = nx * nx, ny * ny, nz * nz
    return (X[0] * a + Y[0] * b + Z[0] * c, X[1] * a + Y[1] * b + Z[1] * c, X[2] * a + Y[2] * b + Z[2] * c)


def schlick(f0, nv):
    k = 1 - nv
    k2 = k * k
    return f0 + (1 - f0) * k2 * k2 * k


SRGB_N = 4096
SRGB_LUT = bytes(round(255 * (v * 12.92 if v <= 0.0031308 else 1.055 * v ** 0.41666 - 0.055))
                 for v in (i / (SRGB_N - 1) for i in range(SRGB_N)))


def tone(r, g, b):
    """three.js NeutralToneMapping (L101, exposure 1.05), then the sRGB transfer: linear light to 0-255 floats."""
    r, g, b = r * EXPOSURE, g * EXPOSURE, b * EXPOSURE
    x = min(r, g, b)
    off = x - 6.25 * x * x if x < 0.08 else 0.04
    r, g, b = r - off, g - off, b - off
    peak = max(r, g, b)
    if peak >= 0.76:
        d = 0.24
        new = 1 - d * d / (peak + d - 0.76)
        k = new / peak
        r, g, b = r * k, g * k, b * k
        w = 1 - 1 / (0.15 * (peak - new) + 1)
        r, g, b = r + (new - r) * w, g + (new - g) * w, b + (new - b) * w
    n = SRGB_N - 1
    L = SRGB_LUT
    return (L[int((r if r < 1 else 1.0) * n + 0.5)] if r > 0 else 0, L[int((g if g < 1 else 1.0) * n + 0.5)] if g > 0 else 0,
            L[int((b if b < 1 else 1.0) * n + 0.5)] if b > 0 else 0)


def ray_box(ox, oy, oz, dx, dy, dz, lo, hi):
    """Entry distance and outward normal axis (0-2, sign) of a ray into an axis-aligned box, or None."""
    t0, t1, axis, sgn = -1e30, 1e30, -1, 0
    for k, o, d in ((0, ox, dx), (1, oy, dy), (2, oz, dz)):
        if -1e-12 < d < 1e-12:
            if o < lo[k] or o > hi[k]:
                return None
            continue
        a, b = (lo[k] - o) / d, (hi[k] - o) / d
        s = -1
        if a > b:
            a, b, s = b, a, 1
        if a > t0:
            t0, axis, sgn = a, k, s
        if b < t1:
            t1 = b
        if t0 > t1:
            return None
    if t1 < 0 or t0 < 0:
        return None
    return t0, axis, sgn


def ray_seat(ox, oy, oz, dx, dy, dz, sx):
    """A stool seat (cylinder, L303) hit: (t, nx, ny, nz) or None."""
    cx, cz = ox - sx, oz - STOOL_Z
    y0, y1 = SEAT_Y - SEAT_H / 2, SEAT_Y + SEAT_H / 2
    best = None
    if dy < 0:                                    # the top cap
        t = (y1 - oy) / dy
        if t > 0:
            px, pz = cx + dx * t, cz + dz * t
            if px * px + pz * pz <= SEAT_R * SEAT_R:
                best = (t, 0.0, 1.0, 0.0)
    a = dx * dx + dz * dz
    if a > 1e-12:
        b = cx * dx + cz * dz
        c = cx * cx + cz * cz - SEAT_R * SEAT_R
        disc = b * b - a * c
        if disc >= 0:
            t = (-b - math.sqrt(disc)) / a
            if t > 0 and y0 <= oy + dy * t <= y1 and (best is None or t < best[0]):
                px, pz = cx + dx * t, cz + dz * t
                best = (t, px / SEAT_R, 0.0, pz / SEAT_R)
    return best


def in_sun_shadow(px, py, pz, seats=True):
    """True when the sun (L166) is blocked at this point by the worktop, the base or a stool seat."""
    sx, sy, sz = SUN
    ox, oy, oz = px + sx * 1e-4, py + sy * 1e-4, pz + sz * 1e-4
    if ray_box(ox, oy, oz, sx, sy, sz, *WORKTOP) or ray_box(ox, oy, oz, sx, sy, sz, *BASE):
        return True
    if seats:
        for x in STOOL_XS:
            if ray_seat(ox, oy, oz, sx, sy, sz, x):
                return True
    return False


def lit(al, nx, ny, nz, dx, dy, dz, coat, shadow):
    """Diffuse (HDR irradiance + the sun) under an optional clear coat. Returns (light without sun, sun part)."""
    e = irradiance(nx, ny, nz)
    ndl = nx * SUN[0] + ny * SUN[1] + nz * SUN[2]
    ndl = ndl if ndl > 0 else 0.0
    k = ndl / math.pi * (1 - SHADOW_INTENSITY * shadow)
    keep, cr, cg, cb = 1.0, 0.0, 0.0, 0.0
    if coat:
        nv = -(dx * nx + dy * ny + dz * nz)
        f = coat * schlick(0.04, nv if nv > 0 else 0.0)
        dn = dx * nx + dy * ny + dz * nz
        er = env(dx - 2 * dn * nx, dy - 2 * dn * ny, dz - 2 * dn * nz)
        keep, cr, cg, cb = 1 - f, er[0] * f, er[1] * f, er[2] * f
    base = (al[0] * e[0] * keep + cr, al[1] * e[1] * keep + cg, al[2] * e[2] * keep + cb)
    sun = (al[0] * SUN_RGB[0] * k * keep, al[1] * SUN_RGB[1] * k * keep, al[2] * SUN_RGB[2] * k * keep)
    return base, sun


def _prefix(values):
    out, acc = [0.0], 0.0
    for v in values:
        acc += v
        out.append(acc)
    return out


_PLANK = base64.b64decode("".join(PLANK_PROFILE_B64))
PLANK_N = len(_PLANK) // 3
PLANK_SUMS = [_prefix(srgb_to_linear(_PLANK[i * 3 + k] / 255) for i in range(PLANK_N)) for k in range(3)]
TILE_U = _prefix(c / 128 for c in base64.b64decode("".join(TILE_U_B64)))
TILE_V = _prefix(c / 128 for c in base64.b64decode("".join(TILE_V_B64)))


def box_mean(sums, a, b):
    """Mean of a repeating profile (given by its prefix sums) over [a, b] in repeats: the pixel's footprint, so thin
    lines blend in by how much of the pixel they cover and detail finer than a pixel averages out."""
    n = len(sums) - 1
    if b - a >= 1:
        return sums[n] / n

    def upto(x):
        k = math.floor(x)
        f = (x - k) * n
        i = int(f)
        part = sums[i] + (sums[i + 1] - sums[i]) * (f - i) if i < n else sums[n]
        return k * sums[n] + part
    if b - a < 1e-9:
        i = int((a % 1.0) * n) % n
        return sums[i + 1] - sums[i]
    return (upto(b) - upto(a)) / ((b - a) * n)


def footprint(o, d, e1, e2, k, c, a):
    """How far world axis a moves between this pixel and its right and lower neighbours, on the plane axis k = c.
    d is the pixel's ray direction (any length), e1 and e2 the change of d to those neighbours."""
    t = (c - o[k]) / d[k]
    p = o[a] + d[a] * t
    w = 0.0
    for e in (e1, e2):
        dk = d[k] + e[k]
        if -1e-12 < dk < 1e-12:
            return 1e9
        w = max(w, abs(o[a] + (d[a] + e[a]) * ((c - o[k]) / dk) - p))
    return w


def plank_albedo(z, fz):
    """The walnut at worktop depth z over a footprint fz: the photo is turned so its strips run along the island."""
    s = (z + TOP_D / 2) / PLANK_TILE
    h = fz / PLANK_TILE / 2
    return tuple(box_mean(PLANK_SUMS[k], s - h, s + h) for k in range(3))


def tile_albedo(u, v, fu, fv):
    """The white tiles (L263-280) at face position (u, v) in units, over a footprint (fu, fv)."""
    m = box_mean(TILE_U, (u - fu / 2) / TILE, (u + fu / 2) / TILE) * box_mean(TILE_V, (v - fv / 2) / TILE, (v + fv / 2) / TILE)
    return (TILE_MEAN[0] * m, TILE_MEAN[1] * m, TILE_MEAN[2] * m)


class View:
    """Per terminal size: picture pixels, camera distance, ray tables and the vignette."""

    def __init__(self, cols, rows):
        self.cols, self.rows = cols, rows
        PW, PH = cols, rows * 2
        self.PW, self.PH = PW, PH
        self.aspect = PW / PH
        self.dist = cam_dist(self.aspect)
        tan = math.tan(math.pi / 180 * 0.5 * FOV)
        self.AX = [((px + 0.5) / PW * 2 - 1) * tan * self.aspect for px in range(PW)]
        self.AY = [(1 - (py + 0.5) / PH * 2) * tan for py in range(PH)]
        va = []
        for py in range(PH):
            for px in range(PW):
                u, v = ((px + 0.5) / PW - 0.5) / 0.75, ((py + 0.5) / PH - 0.48) / 0.70
                p = math.sqrt(u * u + v * v)
                va.append(VIGNETTE[3] * min(1.0, max(0.0, (p - 0.55) / 0.45)))
        self.VA = va
        self.layer = None
        self.building = None

    def camera(self, t):
        return Camera(cam_position(self.dist, t), self.aspect)


def drift_key(cam):
    return round(cam.pos[0] / 0.02)          # the static layer is rebuilt when the drifting camera moves 0.02


class Layer:
    """Everything that does not move, for one camera position: room, shadows on the floor, island, stools."""

    def __init__(self, view, cam):
        self.view, self.cam, self.key = view, cam, drift_key(cam)
        n = view.PW * view.PH
        self.R8, self.G8, self.B8 = bytearray(n), bytearray(n), bytearray(n)
        self.LR, self.LG, self.LB = [0.0] * n, [0.0] * n, [0.0] * n
        self.D = [1e30] * n                       # distance along the ray, for the stool legs
        self.top = {}                             # pixel -> (x, z, base rgb, sun rgb, wet multiplier, wet rgb)
        self.grid = {}                            # (cell x, cell z) -> pixels on the worktop top
        self.row = 0

    def done(self):
        return self.row >= self.view.PH

    def build(self, rows=None):
        """Render the next rows (all when rows is None). Returns True once the layer is complete."""
        v, cam = self.view, self.cam
        PW, PH = v.PW, v.PH
        ox, oy, oz = cam.pos
        fx, fy, fz = cam.f
        rx, ry, rz = cam.x
        ux, uy, uz = cam.y
        end = PH if rows is None else min(PH, self.row + rows)
        sx, sy = v.AX[1] - v.AX[0], v.AY[1] - v.AY[0]
        e1, e2 = (rx * sx, ry * sx, rz * sx), (ux * sy, uy * sy, uz * sy)     # ray change to the next column and row
        for py in range(self.row, end):
            ay = v.AY[py]
            bx, by, bz = fx + ux * ay, fy + uy * ay, fz + uz * ay
            for px in range(PW):
                ax = v.AX[px]
                dx, dy, dz = bx + rx * ax, by + ry * ax, bz + rz * ax
                ln = math.sqrt(dx * dx + dy * dy + dz * dz)
                self.shade_pixel(py * PW + px, ox, oy, oz, dx / ln, dy / ln, dz / ln, (dx, dy, dz), e1, e2)
        if not rows:
            self.legs()
        self.row = end
        if self.done() and rows is not None:
            self.legs()
        return self.done()

    def put(self, i, lin, srgb=None):
        """Store a pixel: linear light (tone mapped) or, for the photo, sRGB bytes as they are. Vignette on both."""
        if srgb is None:
            r, g, b = tone(*lin)
        else:
            r, g, b = srgb
        a = self.view.VA[i]
        if a:
            k = 1 - a
            r, g, b = r * k + VIGNETTE[0] * a, g * k + VIGNETTE[1] * a, b * k + VIGNETTE[2] * a
        self.R8[i], self.G8[i], self.B8[i] = int(r + 0.5), int(g + 0.5), int(b + 0.5)
        self.LR[i], self.LG[i], self.LB[i] = lin

    def shade_pixel(self, i, ox, oy, oz, dx, dy, dz, d, e1, e2):
        hit, kind, nrm = None, None, None
        h = ray_box(ox, oy, oz, dx, dy, dz, *WORKTOP)
        if h:
            hit, kind = h[0], "top"
            nrm = [0.0, 0.0, 0.0]
            nrm[h[1]] = float(h[2])
        h = ray_box(ox, oy, oz, dx, dy, dz, *BASE)
        if h and (hit is None or h[0] < hit):
            hit, kind = h[0], "base"
            nrm = [0.0, 0.0, 0.0]
            nrm[h[1]] = float(h[2])
        for x in STOOL_XS:
            h = ray_seat(ox, oy, oz, dx, dy, dz, x)
            if h and (hit is None or h[0] < hit):
                hit, kind, nrm = h[0], "seat", list(h[1:])
        if hit is None:
            self.floor_pixel(i, ox, oy, oz, dx, dy, dz)
            return
        self.D[i] = hit
        px_, py_, pz_ = ox + dx * hit, oy + dy * hit, oz + dz * hit
        nx, ny, nz = nrm
        o = (ox, oy, oz)
        if kind == "top" and ny > 0.5:
            al = plank_albedo(pz_, footprint(o, d, e1, e2, 1, 0.0, 2))
            base, sun = lit(al, 0.0, 1.0, 0.0, dx, dy, dz, WOOD_COAT, 0.0)
            nv = -dy
            fw, fc = schlick(F0_WATER, nv), schlick(0.04, nv)
            er = env(dx, -dy, dz)
            wk = WATER["env"] * (fw * (1 - fc) + fc)
            self.top[i] = (px_, pz_, base, sun, (1 - fw) * (1 - fc), (er[0] * wk, er[1] * wk, er[2] * wk))
            self.grid.setdefault((math.floor(px_ / 0.25), math.floor(pz_ / 0.25)), []).append(i)
            self.put(i, (base[0] + sun[0], base[1] + sun[1], base[2] + sun[2]))
            return
        if kind == "top":
            al, coat = PLANK_MEAN, WOOD_COAT
        elif kind == "base" and ny == 0:      # the four tiled sides; each face's tiles start at its own corner
            k = 0 if nx else 2
            c = (BASE_W / 2 if k == 0 else BASE_D / 2) * (nx + nz)
            a = 2 if k == 0 else 0
            u = (pz_ if a == 2 else px_) + (BASE_D / 2 if a == 2 else BASE_W / 2)
            al = tile_albedo(u, py_ - FLOOR_Y, footprint(o, d, e1, e2, k, c, a), footprint(o, d, e1, e2, k, c, 1))
            coat = 0.6                          # L273: the tiles' clear coat
        elif kind == "base":
            al, coat = TILE_MEAN, 0.6
        else:
            al, coat = STOOL_ALBEDO, 0.0
        shadow = 1.0 if in_sun_shadow(px_, py_, pz_) else 0.0
        base, sun = lit(al, nx, ny, nz, dx, dy, dz, coat, shadow)
        if kind == "seat":                      # MeshStandardMaterial, roughness 0.55: a soft F0 0.04 reflection
            nv = -(dx * nx + dy * ny + dz * nz)
            f = schlick(0.04, nv if nv > 0 else 0.0)
            dn = -nv
            er = env(dx - 2 * dn * nx, dy - 2 * dn * ny, dz - 2 * dn * nz)
            base = (base[0] * (1 - f) + er[0] * f, base[1] * (1 - f) + er[1] * f, base[2] * (1 - f) + er[2] * f)
        self.put(i, (base[0] + sun[0], base[1] + sun[1], base[2] + sun[2]))

    def floor_pixel(self, i, ox, oy, oz, dx, dy, dz):
        """The room photo on the GroundedSkybox (L152-155), darkened where the island or a stool shades the floor."""
        if dy < 0:
            t = (FLOOR_Y - oy) / dy
            px, pz = ox + dx * t, oz + dz * t
            ux, uy, uz = px, FLOOR_Y - SKY_CENTRE_Y, pz
            if uy / math.sqrt(ux * ux + uy * uy + uz * uz) < SKY_FLAT:
                c = room_srgb(ux, uy, uz)
                if in_sun_shadow(px, FLOOR_Y, pz):
                    k = 1 - SHADOW_ALPHA
                    c = (c[0] * k, c[1] * k, c[2] * k)
                self.D[i] = t
                self.put(i, tuple(srgb_to_linear(v / 255) for v in c), c)
                return
        # Beyond the flat floor the skybox bends up into a sphere 80 units out; seen from here, nearly the view ray.
        c = room_srgb(dx, min(dy, -1e-3), dz)
        self.put(i, tuple(srgb_to_linear(v / 255) for v in c), c)

    def legs(self):
        """Stool legs and foot rings (L306-318), thin enough to draw as depth-tested lines."""
        cam = self.cam
        lin = tuple(a * (e + s / math.pi * 0.5) for a, e, s in zip(STOOL_ALBEDO, irradiance(0.0, 0.0, 1.0), SUN_RGB))
        for sx in STOOL_XS:
            for k in range(4):
                a = (k / 4) * math.pi * 2 + math.pi / 4
                top = (sx + math.cos(a) * LEG_TOP_R, SEAT_Y - 0.04, STOOL_Z + math.sin(a) * LEG_TOP_R)
                foot = (sx + math.cos(a) * LEG_FOOT_R, FLOOR_Y, STOOL_Z + math.sin(a) * LEG_FOOT_R)
                self.line(cam, top, foot, lin)
            pts = [(sx + math.cos(a) * RING_R, RING_Y, STOOL_Z + math.sin(a) * RING_R)
                   for a in (j / 24 * math.pi * 2 for j in range(25))]
            for p, q in zip(pts, pts[1:]):
                self.line(cam, p, q, lin)

    def line(self, cam, p, q, lin):
        v = self.view
        a, b = cam.ndc(p), cam.ndc(q)
        if a[2] <= 0.1 or b[2] <= 0.1:
            return
        x0, y0 = (a[0] + 1) / 2 * v.PW, (1 - a[1]) / 2 * v.PH
        x1, y1 = (b[0] + 1) / 2 * v.PW, (1 - b[1]) / 2 * v.PH
        n = int(max(abs(x1 - x0), abs(y1 - y0))) + 1
        for s in range(n + 1):
            w = s / n
            x, y = int(x0 + (x1 - x0) * w), int(y0 + (y1 - y0) * w)
            if 0 <= x < v.PW and 0 <= y < v.PH:
                i = y * v.PW + x
                wx, wy, wz = p[0] + (q[0] - p[0]) * w, p[1] + (q[1] - p[1]) * w, p[2] + (q[2] - p[2]) * w
                dist = math.sqrt((wx - cam.pos[0]) ** 2 + (wy - cam.pos[1]) ** 2 + (wz - cam.pos[2]) ** 2)
                if dist < self.D[i]:
                    self.D[i] = dist
                    self.put(i, lin)


def frost_texel(frost, u, v):
    """The frost normal map (L326-357) at uv, as a tangent-space offset scaled by normalScale 0.45 (L370)."""
    o = ((int(v * FROST_N) % FROST_N) * FROST_N + int(u * FROST_N) % FROST_N) * 4
    k = ICE["normal_scale"] / 127.5
    return (frost[o] - 127.5) * k, (frost[o + 1] - 127.5) * k


class Frame:
    """One picture: the static layer, plus puddles, cube shadows and the ice for this moment."""

    def __init__(self, layer):
        self.R8, self.G8, self.B8 = layer.R8[:], layer.G8[:], layer.B8[:]
        self.LR, self.LG, self.LB = layer.LR[:], layer.LG[:], layer.LB[:]


def render(sc, view, layer):
    cam = layer.cam
    fr = Frame(layer)
    top, grid = layer.top, layer.grid
    shade = {}                         # top pixel -> [shadowed, wet]
    sx, sy, sz = SUN
    # Cube shadows on the worktop (L169-174): the sun is blocked by the cube's box.
    for c in sc.cubes:
        b = c.body
        p = b.ip
        hh = c.size / 2
        if p[1] - hh * 1.8 > 2.5 or hh <= 0:
            continue
        cx, cz = p[0] - sx * (p[1] / sy), p[2] - sz * (p[1] / sy)
        reach = hh * 1.8 + 0.05
        e = quat_mat(b.iq)
        for gx in range(math.floor((cx - reach) / 0.25), math.floor((cx + reach) / 0.25) + 1):
            for gz in range(math.floor((cz - reach) / 0.25), math.floor((cz + reach) / 0.25) + 1):
                for i in grid.get((gx, gz), ()):
                    t = top[i]
                    qx, qz = t[0] - p[0], t[1] - p[2]
                    qy = -p[1]
                    lx = e[0] * qx + e[3] * qy + e[6] * qz
                    ly = e[1] * qx + e[4] * qy + e[7] * qz
                    lz = e[2] * qx + e[5] * qy + e[8] * qz
                    dlx = e[0] * sx + e[3] * sy + e[6] * sz
                    dly = e[1] * sx + e[4] * sy + e[7] * sz
                    dlz = e[2] * sx + e[5] * sy + e[8] * sz
                    if ray_box(lx, ly, lz, dlx, dly, dlz, (-hh, -hh, -hh), (hh, hh, hh)):
                        shade.setdefault(i, [0, 0])[0] = 1
    # Puddles (L383-407, L560-571): the spill outline and its droplets, clipped to the worktop (L484-489).
    for pud in [c.puddle for c in sc.cubes] + [p[0] for p in sc.puddles]:
        k = pud.scale
        if k < 0.004:
            continue
        reach = k * pud.reach
        co, si = pud.cos, pud.sin
        for gx in range(math.floor((pud.x - reach) / 0.25), math.floor((pud.x + reach) / 0.25) + 1):
            for gz in range(math.floor((pud.z - reach) / 0.25), math.floor((pud.z + reach) / 0.25) + 1):
                for i in grid.get((gx, gz), ()):
                    t = top[i]
                    if abs(t[0]) > PUDDLE_X or abs(t[1]) > PUDDLE_Z:
                        continue
                    wx, wz = (t[0] - pud.x) / k, (t[1] - pud.z) / k
                    lx, lz = wx * co - wz * si, wx * si + wz * co
                    if inside_outline(pud.spill, lx, -lz) or any(
                            inside_outline(o, (lx - ddx) / s, -(lz - ddz) / s) for ddx, ddz, s, o in pud.drops):
                        shade.setdefault(i, [0, 0])[1] = 1
    for i, (sh, wet) in shade.items():
        t = top[i]
        base, sun, wm, wa = t[2], t[3], t[4], t[5]
        f = 1 - SHADOW_INTENSITY * sh
        r, g, b = base[0] + sun[0] * f, base[1] + sun[1] * f, base[2] + sun[2] * f
        if wet:
            r, g, b = r * wm + wa[0], g * wm + wa[1], b * wm + wa[2]
        write(fr, view, i, (r, g, b))
    draw_ice(sc, view, cam, fr)
    return fr


def inside_outline(pts, x, y):
    """Is shape point (x, y) inside a spill outline (72 points around the origin, star-shaped)?"""
    rr = x * x + y * y
    if rr > 3.2:                  # 1 + the five harmonics at their largest is under 1.75
        return False
    a = (math.atan2(y, x) / (2 * math.pi)) % 1.0 * 72
    i = int(a)
    f = a - i
    p, q = pts[i % 72], pts[(i + 1) % 72]
    r = math.hypot(p[0], p[1]) * (1 - f) + math.hypot(q[0], q[1]) * f
    return rr <= r * r


def write(fr, view, i, lin):
    fr.LR[i], fr.LG[i], fr.LB[i] = lin
    r, g, b = tone(*lin)
    a = view.VA[i]
    if a:
        k = 1 - a
        r, g, b = r * k + VIGNETTE[0] * a, g * k + VIGNETTE[1] * a, b * k + VIGNETTE[2] * a
    fr.R8[i], fr.G8[i], fr.B8[i] = int(r + 0.5), int(g + 0.5), int(b + 0.5)


def draw_ice(sc, view, cam, fr):
    """The frosted cubes (L358-374), drawn back to front: a rounded box per pixel, its frost normal map, the room
    reflected (Fresnel at IOR 1.31, clear coat, envMapIntensity 1.6), the counter behind seen through an icy-blue
    body (attenuation a9dcf5 over 0.35, 0.7 x size thick), and the sun's glint."""
    PW, PH, AX, AY = view.PW, view.PH, view.AX, view.AY
    ox, oy, oz = cam.pos
    fx, fy, fz = cam.f
    rx, ry, rz = cam.x
    ux, uy, uz = cam.y
    tan = cam.tan
    frost = sc.frost
    order = sorted(sc.cubes, key=lambda c: -((c.body.ip[0] - ox) ** 2 + (c.body.ip[1] - oy) ** 2 + (c.body.ip[2] - oz) ** 2))
    sx, sy, sz = SUN
    for c in order:
        p = c.body.ip
        size = c.size
        hh = size / 2
        rad = CUBE_RADIUS * size
        inner = hh - rad
        nd = cam.ndc(p)
        if nd[2] <= 0.2:
            continue
        sr = hh * 1.7321 / (nd[2] * tan) * PH / 2 + 1
        cxp, cyp = (nd[0] + 1) / 2 * PW, (1 - nd[1]) / 2 * PH
        x0, x1 = max(0, int(cxp - sr)), min(PW - 1, int(cxp + sr) + 1)
        y0, y1 = max(0, int(cyp - sr)), min(PH - 1, int(cyp + sr) + 1)
        if x0 > x1 or y0 > y1:
            continue
        e = quat_mat(c.body.iq)
        lox, loy, loz = ox - p[0], oy - p[1], oz - p[2]
        lo = (e[0] * lox + e[3] * loy + e[6] * loz, e[1] * lox + e[4] * loy + e[7] * loz, e[2] * lox + e[5] * loy + e[8] * loz)
        depth = ICE["thickness"] * size / ICE["distance"]      # three's volumeAttenuation: att ** (thickness / distance)
        T = (ICE_ATT[0] ** depth, ICE_ATT[1] ** depth, ICE_ATT[2] ** depth)
        for py in range(y0, y1 + 1):
            ay = AY[py]
            bx, by, bz = fx + ux * ay, fy + uy * ay, fz + uz * ay
            for px in range(x0, x1 + 1):
                ax = AX[px]
                dx, dy, dz = bx + rx * ax, by + ry * ax, bz + rz * ax
                ln = math.sqrt(dx * dx + dy * dy + dz * dz)
                dx, dy, dz = dx / ln, dy / ln, dz / ln
                ldx = e[0] * dx + e[3] * dy + e[6] * dz
                ldy = e[1] * dx + e[4] * dy + e[7] * dz
                ldz = e[2] * dx + e[5] * dy + e[8] * dz
                h = ray_box(lo[0], lo[1], lo[2], ldx, ldy, ldz, (-hh, -hh, -hh), (hh, hh, hh))
                if not h:
                    continue
                t = h[0]
                hit = False
                for _ in range(6):                   # march onto the rounded box from where the ray enters its box
                    qx, qy, qz = lo[0] + ldx * t, lo[1] + ldy * t, lo[2] + ldz * t
                    ex, ey, ez = abs(qx) - inner, abs(qy) - inner, abs(qz) - inner
                    mx, my, mz = max(ex, 0.0), max(ey, 0.0), max(ez, 0.0)
                    dist = math.sqrt(mx * mx + my * my + mz * mz) + min(max(ex, ey, ez), 0.0) - rad
                    if dist < 0.02 * size:
                        hit = True
                        break
                    t += dist
                if not hit:
                    continue
                ln = math.sqrt(mx * mx + my * my + mz * mz)
                if ln > 1e-9:
                    lnx, lny, lnz = math.copysign(mx, qx) / ln, math.copysign(my, qy) / ln, math.copysign(mz, qz) / ln
                else:
                    k = max(range(3), key=lambda j: (ex, ey, ez)[j])
                    lnx, lny, lnz = [(math.copysign(1.0, (qx, qy, qz)[j]) if j == k else 0.0) for j in range(3)]
                # the frost map on the face this point belongs to
                ax_, ay_, az_ = abs(qx), abs(qy), abs(qz)
                if ax_ >= ay_ and ax_ >= az_:
                    tu, tv = frost_texel(frost, qz / size + 0.5, qy / size + 0.5)
                    lny, lnz = lny + tv, lnz + tu
                elif ay_ >= az_:
                    tu, tv = frost_texel(frost, qx / size + 0.5, qz / size + 0.5)
                    lnx, lnz = lnx + tu, lnz + tv
                else:
                    tu, tv = frost_texel(frost, qx / size + 0.5, qy / size + 0.5)
                    lnx, lny = lnx + tu, lny + tv
                nx = e[0] * lnx + e[1] * lny + e[2] * lnz
                ny = e[3] * lnx + e[4] * lny + e[5] * lnz
                nz = e[6] * lnx + e[7] * lny + e[8] * lnz
                ln = math.sqrt(nx * nx + ny * ny + nz * nz)
                nx, ny, nz = nx / ln, ny / ln, nz / ln
                dn = dx * nx + dy * ny + dz * nz
                if dn > 0:                              # a frost normal tipped away: use its mirror
                    nx, ny, nz = nx - 2 * dn * dx, ny - 2 * dn * dy, nz - 2 * dn * dz
                    dn = -dn
                nv = -dn
                fi, fc = schlick(F0_ICE, nv), ICE["clearcoat"] * schlick(0.04, nv)
                er = env(dx - 2 * dn * nx, dy - 2 * dn * ny, dz - 2 * dn * nz)
                i = py * PW + px
                ke = ICE["env"]
                kt = (1 - fi) * (1 - fc)
                ks = (fi * (1 - fc) + fc) * ke
                r = fr.LR[i] * T[0] * kt + er[0] * ks
                g = fr.LG[i] * T[1] * kt + er[1] * ks
                b = fr.LB[i] * T[2] * kt + er[2] * ks
                hx, hy, hz = sx - dx, sy - dy, sz - dz
                hl = math.sqrt(hx * hx + hy * hy + hz * hz)
                nh = (nx * hx + ny * hy + nz * hz) / hl
                ndl = nx * sx + ny * sy + nz * sz
                if nh > 0.9 and ndl > 0:                 # GGX highlight of the sun at roughness 0.16
                    den = nh * nh * (GLINT_A2 - 1) + 1
                    spec = GLINT_A2 / (math.pi * den * den) * schlick(F0_ICE + 0.04, nv) / (4 * nv + 1e-3)
                    r += SUN_RGB[0] * spec
                    g += SUN_RGB[1] * spec
                    b += SUN_RGB[2] * spec
                write(fr, view, i, (r, g, b))


def click_drop(sc, view, cam, col, row):
    """L496-499: the click's ray meets the counter plane y = 0 and a cube drops there."""
    nx = (col + 0.5) / view.cols * 2 - 1
    ny = 1 - (row + 0.5) / view.rows * 2
    hit = cam.floor_hit(nx, ny)
    if hit:
        sc.drop_cube(hit[0], hit[1])
    return hit


# ---------- terminal output ----------
RAMP = " .,:-~=+*vxo%#&W@"
HUD_BG, HUD_FG = (243, 239, 232), (43, 33, 24)       # L14-15: --sky #f3efe8, --ink #2b2118
STATUS_ROWS = 2
MIN_W, MIN_H = 40, 14
FPS_CAP = 30
MOUSE_ON, MOUSE_OFF = "\x1b[?1000h\x1b[?1006h", "\x1b[?1000l\x1b[?1006l"   # SGR click reports
MOUSE_RE = re.compile(r"\x1b\[<(\d+);(\d+);(\d+)([Mm])")
ESC_PREFIX_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*|O)")      # a sequence cut off mid-way
CSI_RE = re.compile(r"\x1b(\[[0-?]*[ -/]*[@-~]|O.)")          # any complete CSI or SS3 key sequence


def to_ansi(fr, view, lines):
    r8, g8, b8 = fr.R8, fr.G8, fr.B8
    PW = view.PW
    out = ["\x1b[H\x1b[48;2;%d;%d;%dm\x1b[38;2;%d;%d;%dm" % (HUD_BG + HUD_FG)]
    for s in lines:
        out.append(s + "\r\n")
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        last = None
        for x in range(PW):
            cell = (r8[a + x], g8[a + x], b8[a + x], r8[b + x], g8[b + x], b8[b + x])
            if cell == last:
                out.append("\u2580")
            else:
                out.append("\x1b[38;2;%d;%d;%d;48;2;%d;%d;%dm\u2580" % cell)
                last = cell
        if k < view.rows - 1:
            out.append("\r\n")
    return "".join(out)


def to_text(fr, view):
    r8, g8, b8 = fr.R8, fr.G8, fr.B8
    PW, n = view.PW, len(RAMP) - 1
    rows = []
    for k in range(view.rows):
        a, b = 2 * k * PW, (2 * k + 1) * PW
        s = []
        for x in range(PW):
            m = (max(r8[a + x], g8[a + x], b8[a + x]) + max(r8[b + x], g8[b + x], b8[b + x])) / 510
            s.append(RAMP[min(n, int(m * n + 0.5))])
        rows.append("".join(s).rstrip())
    return rows


def status_lines(sc, W, paused, fps):
    first = "%s \u00b7 %s \u00b7 t %.1fs%s%s" % (TITLE, sc.status(), sc.t, " \u00b7 %.0f fps" % fps if fps else "",
                                               " \u00b7 paused" if paused else "")
    second = "click drop \u00b7 D drop 8 \u00b7 S shake \u00b7 C clear \u00b7 Space pause \u00b7 R restart \u00b7 Q quit"
    if len(second) + len(HINT) + 3 <= W:
        second = HINT + " \u00b7 " + second
    return [(" " + x)[:W].ljust(W) for x in (first, second)]


_pending = ""   # unfinished escape sequence carried over to the next read


def read_keys(fd):
    """Return keys pressed since the last frame: names, plus ("mouse", b, x, y, down) for SGR mouse events."""
    global _pending
    fresh = ""
    while select.select([fd], [], [], 0)[0]:
        chunk = os.read(fd, 64)
        if not chunk:
            break
        fresh += chunk.decode(errors="ignore")
    data, _pending = _pending + fresh, ""
    keys, i = [], 0
    while i < len(data):
        if data[i] == "\x1b":
            if data[i + 1:i + 2] in ("[", "O") and data[i + 2:i + 3] in ("A", "B", "C", "D"):
                i += 3                                   # arrow keys do nothing here
                continue
            m = MOUSE_RE.match(data, i)
            if m:
                keys.append(("mouse", int(m[1]), int(m[2]), int(m[3]), m[4] == "M"))
                i = m.end()
                continue
            if fresh and ESC_PREFIX_RE.fullmatch(data, i):   # split mid-sequence: finish it next frame
                _pending = data[i:]
                break
            if data.startswith("\x1b[<", i):   # malformed mouse report: skip it, never treat it as Esc
                i += 3
                continue
            m = CSI_RE.match(data, i)          # Home, End, PageUp, F-keys, Shift+arrows...: ignore, don't quit
            if m:
                i = m.end()
                continue
            keys.append("esc")
        else:
            keys.append(data[i].lower())
        i += 1
    return keys


# ---------- checks ----------
def page_constants():
    """The numbers checks/js-twin.mjs reads out of the page itself."""
    ice_att, water_att = hex_linear(ICE["attenuation"]), hex_linear(WATER["attenuation"])
    return {
        "TOP_W": TOP_W, "TOP_D": TOP_D, "TOP_T": TOP_T, "FLOOR_Y": FLOOR_Y, "EYE": EYE, "SKY_RADIUS": SKY_RADIUS,
        "PLANK_TILE": PLANK_TILE, "TILE": TILE, "BASE_W": BASE_W, "BASE_D": BASE_D, "BASE_H": BASE_H,
        "STOOL_XS": list(STOOL_XS), "SEAT_Y": SEAT_Y, "SEAT_R": SEAT_R, "SEAT_H": SEAT_H, "STOOL_TINT": STOOL_TINT,
        "CUBE_RADIUS": CUBE_RADIUS, "TOP_FILLET": TOP_FILLET,
        "GRAVITY": GRAVITY, "ICE_ICE": list(ICE_ICE), "ICE_FLOOR": list(ICE_FLOOR), "HALF_X": HALF_X, "HALF_Z": HALF_Z,
        "SIZE": SIZE, "MAX_CUBES": MAX_CUBES, "EDGE_R": EDGE_R, "FOV": FOV, "LOOK": list(LOOK), "VIEW_DIR": list(VIEW_DIR),
        "CAM_DIST0": CAM_DIST0, "WINDOW_AZ": WINDOW_AZ, "SUN": list(SUN), "SUN_INTENSITY": SUN_INTENSITY,
        "SUN_COLOR": SUN_COLOR, "SHADOW_INTENSITY": SHADOW_INTENSITY, "EXPOSURE": EXPOSURE,
        "ICE": [ICE["roughness"], ICE["thickness"], ICE["ior"], ice_att[0], ice_att[1], ice_att[2], ICE["distance"],
                ICE["clearcoat"], ICE["coat_roughness"], ICE["normal_scale"], ICE["env"]],
        "WATER": [WATER["roughness"], WATER["thickness"], WATER["ior"], water_att[0], water_att[1], water_att[2],
                  WATER["distance"], WATER["env"]],
        "WOOD_COAT": [WOOD_COAT, WOOD_COAT_ROUGH],
    }


TWIN_SIZES = [(120, 76), (80, 76), (240, 116)]
NDC_PROBES = [(-3.5, 0, -2.1), (3.5, 0, -2.1), (3.5, 0, 2.1), (-3.5, 0, 2.1), LOOK, (0, 0, 0), (-3.3, FLOOR_Y, 1.85), (1.2, 0.3, -0.4)]
RAY_PROBES = [(-0.9, -0.9), (0.9, -0.9), (0, 0), (-0.5, 0.4), (0.7, 0.85), (0.95, -0.2)]


def cube_record(c):
    b, p = c.body, c.puddle
    return {"k": c.k, "s": c.s, "p": b.p[:], "q": b.q[:], "w": b.w[:], "mass": b.mass, "inertia": list(b.inertia), "life": c.life,
            "puddle": {"rot": p.rot, "spill": [list(v) for v in p.spill],
                       "drops": [{"p": [dx, dz], "s": s, "outline": [list(v) for v in o]} for dx, dz, s, o in p.drops]}}


def dump_setup(seed):
    out = [{"constants": page_constants()}]
    sc = Scene(seed, initial=False)
    out.append({"frost": list(sc.frost)})
    sc.drop_random(INITIAL_DROPS, INITIAL_GAP)
    sc.now = 10.0
    sc.fire_timers()
    for c in sc.cubes:
        out.append(cube_record(c))
    for W, H in TWIN_SIZES:
        aspect = W / H
        d = cam_dist(aspect)
        cam = Camera(cam_position(d), aspect)
        out.append({"size": [W, H], "camDist": d, "pos": list(cam.pos),
                    "ndc": [list(cam.ndc(p)[:2]) for p in NDC_PROBES],
                    "hits": [list(h) if h else None for h in (cam.floor_hit(x, y) for x, y in RAY_PROBES)]})
    return out


FALL_STEPS = 30


def dump_fall():
    sc = Scene(11, initial=False)
    c = sc.drop_cube(0, 0)
    b = c.body
    out = []
    for n in range(FALL_STEPS):
        sc.world.step(1 / 60)
        out.append({"step": n + 1, "p": b.p[:], "v": b.v[:], "q": b.q[:], "w": b.w[:]})
    return out


def melt_script(sc):
    """The twin's stand-in for world.fixedStep: every cube on or off the counter in a fixed pattern."""
    sc.script_frame += 1
    f = sc.script_frame
    for c in sc.cubes:
        b = c.body
        b.ip = [b.p[0] + 0.001 * f, 0.0 if (c.k + f) % 7 < 4 else 1.0, b.p[2]]


def dump_melt(frames, seed=977):
    sc = Scene(seed, initial=False)
    sc.script_frame = 0
    sc.drop_random(INITIAL_DROPS, INITIAL_GAP)
    sc.now = 10.0
    sc.fire_timers()
    sc.now = 0.0
    out = []
    for f in range(1, frames + 1):
        if f == 40:                               # past MAX_CUBES: the oldest cubes go first
            sc.drop_random(60, DROP8_GAP)
            sc.now += 100.0
            sc.fire_timers()
            sc.now -= 100.0
        sc.frame(0.05, physics=melt_script)
        cam = cam_position(cam_dist(120 / 76), sc.t)
        row = {"f": f, "t": sc.t, "status": sc.status(), "cam": list(cam), "n": len(sc.cubes), "np": len(sc.puddles),
               "size": sum(c.size for c in sc.cubes), "wet": sum(c.puddle.scale for c in sc.cubes)}
        if f % 7 == 0:
            row["cubes"] = [[c.k, c.size, c.body.h, c.body.mass, c.last_fit, c.puddle.scale, c.puddle.x, c.puddle.z,
                             *c.body.inertia, *c.body.iw] for c in sc.cubes]
            row["dry"] = [[p[1], p[0].scale] for p in sc.puddles]
        out.append(row)
    return out


def emit(rows):
    write_safely("".join(json.dumps(r) + "\n" for r in rows))


def write_safely(text):
    try:
        sys.stdout.write(text)
        sys.stdout.flush()
    except BrokenPipeError:
        devnull = os.open(os.devnull, os.O_WRONLY)
        os.dup2(devnull, sys.stdout.fileno())


def parse_args(argv):
    ap = argparse.ArgumentParser(description="Frosted ice cubes dropping and melting on a kitchen island, in the terminal.")
    ap.add_argument("--seed", type=int, default=977, help="random seed (the page's checks use 977, 1954, 2931)")
    ap.add_argument("--at", type=float, metavar="T", help="print one plain-text frame at T seconds and exit")
    ap.add_argument("--dump-setup", action="store_true", help="constants, frost map, drop layout and camera as JSON lines")
    ap.add_argument("--dump-fall", action="store_true", help="a spinning cube in free fall, %d steps, as JSON lines" % FALL_STEPS)
    ap.add_argument("--dump-melt", type=int, metavar="FRAMES", help="the melt and puddle loop for FRAMES frames as JSON lines")
    ap.add_argument("--selftest", action="store_true", help="run the self-checks (exit 0 pass, 1 fail)")
    ap.add_argument("--selftest-control", action="store_true", help="self-checks with gravity halved: must exit 1")
    ap.add_argument("--bench", type=int, metavar="FRAMES", help=argparse.SUPPRESS)
    return ap.parse_args(argv)


def selftest(gravity=GRAVITY):
    ok = True

    def report(name, passed, detail):
        nonlocal ok
        ok = ok and passed
        print("%s  %s: %s" % ("PASS" if passed else "FAIL", name, detail))

    # 1. The seeded generator the page's checks use: Park-Miller, 16807^n mod 2^31 - 1.
    rng = seeded(1)
    got = [round(rng() * 2147483647) for _ in range(3)]
    report("seeded(1)", got == [16807, 282475249, 1622650073], "first draws x (2^31 - 1) = %s" % got)

    # 2. Free fall from rest, as physics-check.mjs: 18 steps of 1/60 s against g t^2 / 2, and against the exact sum
    #    semi-implicit Euler with cannon's damping gives.
    sc = Scene(11, gravity, initial=False)
    c = sc.drop_cube(0, 0)
    b = c.body
    b.w = [0.0, 0.0, 0.0]
    y0 = b.p[1]
    for _ in range(18):
        sc.world.step(1 / 60)
    fall = y0 - b.p[1]
    expected = 0.5 * 9.82 * 0.3 * 0.3
    ld, v, exact = math.pow(1 - 0.01, 1 / 60), 0.0, 0.0
    for _ in range(18):
        v = v * ld + 9.82 / 60
        exact += v / 60
    report("free fall", abs(fall - expected) < 0.025 and b.p[1] > 0.5 and abs(fall - exact) < 1e-12,
           "%.4f m in 0.3 s (g t^2/2 = %.4f, step error %.4f; discrete answer %.12f, off by %.1e)"
           % (fall, expected, fall - expected, exact, abs(fall - exact)))

    # 3. Eighteen cubes come to rest on the island, as physics-check.mjs (same seeds, same drops, same thresholds).
    for seed in (1, 2, 3):
        sc = Scene(seed * 977, gravity, initial=False)
        for _ in range(18):
            x = (sc.rng() - 0.5) * 2.4
            z = (sc.rng() - 0.5) * 1.6
            sc.drop_cube(x, z)
            for _ in range(8):
                sc.world.step(1 / 60)
        for _ in range(15 * 60):
            sc.world.step(1 / 60)
        lowest, fastest, flat, inside = math.inf, 0.0, 0, True
        for c in sc.cubes:
            b, h = c.body, c.s / 2
            lowest = min(lowest, b.p[1] / h)
            fastest = max(fastest, math.sqrt(b.v[0] ** 2 + b.v[1] ** 2 + b.v[2] ** 2))
            flat += abs(b.p[1] - h) < 0.02
            inside = inside and abs(b.p[0]) <= HALF_X and abs(b.p[2]) <= HALF_Z
        report("settle seed %d" % seed, inside and len(sc.cubes) == 18 and lowest > 0.95 and fastest < 0.1,
               "%d cubes, %d flat on the counter, lowest centre %.3f half-sizes up, fastest %.4f units/s, all inside: %s"
               % (len(sc.cubes), flat, lowest, fastest, inside))

    # 4. Three cubes stacked flat stay stacked: each centre within 2 mm of (2k + 1) half-sizes, each on the one below.
    #    cannon-es on this same stack sinks 0.4-1.1 mm in the first 6 s and creeps sideways too (0.2 in 10 s): the
    #    creep is reported, not failed.
    w = World(gravity)
    stack = []
    for k in range(3):
        b = Body(SIZE)
        b.p = [0.0, SIZE * (k + 0.5) + 0.002 * k, 0.0]
        b.pp, b.ip, b.pq, b.iq = b.p[:], b.p[:], b.q[:], b.q[:]
        w.add(b)
        stack.append(b)
    for _ in range(4 * 60):
        w.step(1 / 60)
    err = max(abs(b.p[1] - SIZE * (k + 0.5)) for k, b in enumerate(stack))
    drift = max(math.hypot(b.p[0], b.p[2]) for b in stack)
    offset = max(math.hypot(p.p[0] - q.p[0], p.p[2] - q.p[2]) for p, q in zip(stack, stack[1:]))
    report("stack of three", err < 2e-3 and offset < SIZE / 2, "worst height error %.2e, widest step between neighbours "
           "%.3f (falls off at %.2f), sideways creep %.3f after 4 s" % (err, offset, SIZE / 2, drift))

    # 5. The centre of the screen drops a cube where the view axis meets the counter: LOOK + VIEW_DIR * 0.4 / VIEW_DIR.y.
    cam = Camera(cam_position(cam_dist(120 / 76)), 120 / 76)
    hit = cam.floor_hit(0, 0)
    want = (LOOK[0] + VIEW_DIR[0] * 0.4 / VIEW_DIR[1], LOOK[2] + VIEW_DIR[2] * 0.4 / VIEW_DIR[1])
    err = max(abs(hit[0] - want[0]), abs(hit[1] - want[1]))
    report("centre click", err < 1e-12, "lands at (%.6f, %.6f), off by %.1e" % (hit[0], hit[1], err))

    # 6. Melting (L547-571): shrinks to 0.22 of its size, leaves at its life, puddle 0.05 + 1.15 s, dries in 8 s.
    sc = Scene(5, gravity, initial=False)
    c = sc.drop_cube(0, 0)
    rest = lambda s: [setattr(q.body, "ip", [0.0, 0.0, 0.0]) for q in s.cubes]
    life, s0, pud = c.life, c.s, c.puddle
    while c in sc.cubes and sc.t < 200:
        last_size = c.size
        sc.frame(0.05, physics=rest)
    gone_at = sc.t
    scale0 = sc.puddles[0][2]                     # the puddle's size when its cube went (it has faded one frame since)
    for _ in range(79):
        sc.frame(0.05, physics=rest)
    half = pud.scale
    for _ in range(81):
        sc.frame(0.05, physics=rest)
    passed = (0 <= gone_at - life <= 0.05 + 1e-9 and abs(last_size / s0 - 0.22) < 0.002
              and abs(scale0 - (0.05 + 1.15 * s0)) < 1e-12 and abs(half - scale0 / 2) < 1e-9 and not sc.puddles)
    report("melt and dry", passed, "gone at %.2f s (life %.2f), last size %.4f of start, puddle %.4f (0.05 + 1.15 s = %.4f), "
           "after 4 s %.4f of that, dry after 8 s: %s" % (gone_at, life, last_size / s0, scale0, 0.05 + 1.15 * s0,
                                                           half / scale0, not sc.puddles))

    # 7. The frost map holds unit normals (each byte rounded, so within 1/127.5 per channel).
    fm = frost_normal_map(seeded(3))
    worst = 0.0
    for o in range(0, len(fm), 4):
        n = [fm[o + j] / 127.5 - 1 for j in range(3)]
        worst = max(worst, abs(math.sqrt(n[0] ** 2 + n[1] ** 2 + n[2] ** 2) - 1))
    report("frost normals", worst < 0.015, "%d texels, worst length error %.4f" % (len(fm) // 4, worst))

    # 8. The tone curve: black stays black, a bright white clips, and below the knee it is the plain sRGB transfer.
    mid = tone(0.3 / EXPOSURE + 0.04 / EXPOSURE, 0.3 / EXPOSURE + 0.04 / EXPOSURE, 0.5 / EXPOSURE + 0.04 / EXPOSURE)
    want = tuple(round(255 * (1.055 * v ** 0.41666 - 0.055)) for v in (0.3, 0.3, 0.5))
    report("tone mapping", tone(0, 0, 0) == (0, 0, 0) and tone(50, 50, 50) == (255, 255, 255) and
           all(abs(a - b) <= 1 for a, b in zip(mid, want)), "black %s, white %s, mid %s vs %s"
           % (tone(0, 0, 0), tone(50, 50, 50), mid, want))
    return 0 if ok else 1


def advance(sc, until):
    """Run the scene to time `until` at 30 frames a second with physics at its fixed 1/60 s (no wall-clock bail-out)."""
    sc.world.bail = False
    while sc.t + 1e-9 < until:
        sc.frame(min(1 / 30, until - sc.t))


def scene_size():
    W, H = shutil.get_terminal_size((120, 40))
    return W, H - STATUS_ROWS


def bench(frames, seed):
    """Frame rate as the live loop runs it (wall-clock physics, layer kept in step), with the page's 18 cubes and then
    with the counter full (MAX_CUBES)."""
    W, rows = scene_size()
    sc = Scene(seed)
    view = View(W, rows)
    t0 = time.perf_counter()
    view.layer = Layer(view, view.camera(0.0))
    view.layer.build()
    print("%dx%d static layer: %.0f ms" % (W, rows + STATUS_ROWS, (time.perf_counter() - t0) * 1000))
    advance(sc, 4.0)
    for label in ("page start", "counter full"):
        if label == "counter full":
            sc.world.bail = False
            sc.drop_random(MAX_CUBES - len(sc.cubes), 60)
            advance(sc, sc.t + 6.0)
        sc.world.bail = True
        tim = {"physics": 0.0, "layer": 0.0, "render": 0.0, "encode": 0.0}
        t0 = time.perf_counter()
        for _ in range(frames):
            a = time.perf_counter()
            sc.frame(1 / 30)
            b = time.perf_counter()
            step_layer(view, sc.t)
            c = time.perf_counter()
            fr = render(sc, view, view.layer)
            d = time.perf_counter()
            to_ansi(fr, view, status_lines(sc, W, False, 0))
            e = time.perf_counter()
            tim["physics"] += b - a
            tim["layer"] += c - b
            tim["render"] += d - c
            tim["encode"] += e - d
        total = time.perf_counter() - t0
        print("%dx%d %s: %.1f fps over %d frames, %d cubes, %d physics steps (%s ms per frame)" % (
            W, rows + STATUS_ROWS, label, frames / total, frames, len(sc.cubes), sc.world.steps,
            ", ".join("%s %.1f" % (k, v / frames * 1000) for k, v in tim.items())))


LAYER_ROWS = 6     # rows of the next static layer built per frame while the camera drifts


def step_layer(view, t):
    """Keep the static layer in step with the drifting camera: build the next one a few rows a frame, then swap."""
    cam = view.camera(t)
    if view.layer is None:
        view.layer = Layer(view, cam)
        view.layer.build()
        return
    if view.building is None and drift_key(cam) != view.layer.key:
        view.building = Layer(view, cam)
    if view.building is not None and view.building.build(LAYER_ROWS):
        view.layer, view.building = view.building, None


def main():
    args = parse_args(sys.argv[1:])
    if args.selftest or args.selftest_control:
        g = GRAVITY
        if args.selftest_control:
            g = GRAVITY / 2
            print("control run: gravity halved to %.2f, the checks must fail" % g)
        sys.exit(selftest(g))
    if args.dump_setup:
        emit(dump_setup(args.seed))
        return
    if args.dump_fall:
        emit(dump_fall())
        return
    if args.dump_melt is not None:
        emit(dump_melt(args.dump_melt, args.seed))
        return
    if args.bench:
        bench(args.bench, args.seed)
        return

    if args.at is not None:
        W, rows = scene_size()
        if W < MIN_W or rows < MIN_H - STATUS_ROWS:
            print("Make the terminal at least %dx%d." % (MIN_W, MIN_H))
            return
        sc = Scene(args.seed)
        advance(sc, args.at)
        view = View(W, rows)
        layer = Layer(view, view.camera(sc.t))
        layer.build()
        fr = render(sc, view, layer)
        text = [s.rstrip() for s in status_lines(sc, W, False, 0)] + to_text(fr, view)
        write_safely("\n".join(text) + "\n")
        return

    seed = args.seed
    sc = Scene(seed)                          # built before the terminal changes, so nothing here can strand it
    out = sys.stdout
    fd = sys.stdin.fileno()
    old = None
    if termios and sys.stdin.isatty():
        old = termios.tcgetattr(fd)

    def enter():
        if old:
            tty.setcbreak(fd)
        out.write("\x1b[?1049h\x1b[?25l\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG + (MOUSE_ON if old else ""))
        out.flush()

    def leave():
        if old:
            termios.tcsetattr(fd, termios.TCSADRAIN, old)
        out.write((MOUSE_OFF if old else "") + "\x1b[0m\x1b[2J\x1b[?25h\x1b[?1049l")
        out.flush()

    redraw, suspend = [False], [False]

    def on_suspend(signum, frame):            # Ctrl+Z: only note it; the loop suspends between frames
        suspend[0] = True

    def do_suspend():                         # give the shell a clean terminal, take it back on fg
        suspend[0] = False
        leave()
        signal.signal(signal.SIGTSTP, signal.SIG_DFL)
        os.kill(os.getpid(), signal.SIGTSTP)  # stops here until the shell resumes us
        signal.signal(signal.SIGTSTP, on_suspend)
        enter()
        redraw[0] = True

    if old and hasattr(signal, "SIGTSTP"):
        signal.signal(signal.SIGTSTP, on_suspend)
    enter()
    view, size, paused = None, None, False
    fps, frames, acc = 0.0, 0, 0.0
    last = time.monotonic()
    try:
        while True:
            if suspend[0]:
                do_suspend()
            now = time.monotonic()
            dt, last = min(0.1, now - last), now
            W, rows = scene_size()
            if (W, rows) != size or redraw[0]:
                size, redraw[0] = (W, rows), False
                out.write("\x1b[0m\x1b[48;2;%d;%d;%dm\x1b[2J" % HUD_BG)
                view = View(W, rows) if W >= MIN_W and rows >= MIN_H - STATUS_ROWS else None
                if view:
                    step_layer(view, sc.t)
                sc.world.last_call = None            # building the picture is not scene time
                last = time.monotonic()
            for k in read_keys(fd) if old else []:
                if isinstance(k, tuple):
                    _, b, x, y, down = k
                    r = y - 1 - STATUS_ROWS
                    if down and not b & 64 and not b & 3 and view and r >= 0:   # left button press; wheel ignored
                        click_drop(sc, view, view.layer.cam, x - 1, r)
                    continue
                if k in ("q", "esc"):
                    return
                if k == " ":
                    paused = not paused
                    sc.world.last_call = None
                elif k == "r":
                    seed += 1
                    sc = Scene(seed)
                elif k == "d":
                    sc.drop_random(DROP8, DROP8_GAP)
                elif k == "s":
                    sc.shake()
                elif k == "c":
                    sc.clear()
            if not view:
                out.write("\x1b[H\x1b[38;2;43;33;24mMake the terminal at least %dx%d." % (MIN_W, MIN_H))
                out.flush()
                time.sleep(0.3)
                continue
            if not paused:
                sc.frame(dt)
            step_layer(view, sc.t)
            fr = render(sc, view, view.layer)
            out.write(to_ansi(fr, view, status_lines(sc, W, paused, fps)))
            out.flush()
            spent = time.monotonic() - now
            frames += 1
            acc += max(spent, 1 / FPS_CAP)
            if acc >= 0.5:
                fps, frames, acc = frames / acc, 0, 0.0
            if spent < 1 / FPS_CAP:
                time.sleep(1 / FPS_CAP - spent)
    except KeyboardInterrupt:
        pass
    finally:
        leave()


if __name__ == "__main__":
    main()
