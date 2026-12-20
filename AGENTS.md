# PythonIceStackTerminal Repository Instructions

## Scope

PythonIceStackTerminal is a single Python 3 script, `icestack.py`, that draws frosted ice cubes dropping, stacking and melting on a walnut kitchen island, in the terminal with 24-bit colour upper half blocks. It uses the standard library only and has no build step. `checks/js-twin.mjs` is a Node script that compares it with its three.js twin. Do not add third-party packages (numpy included), a `requirements.txt`, a framework, a curses dependency, a backend or analytics unless the project owner explicitly asks.

## Behavior contracts

- Standard library only. `termios` and `tty` are optional: without them (non-POSIX) the scene plays without keyboard or mouse controls.
- The scene logic (the `PAGE` section, down to `END PAGE`, plus the scene's drop, remove, shake, clear and loop code) is a line-for-line port of the page's pure logic in `ThreeJSIceStack/index.html`: the seeded generator, the frost normal map, the spill outlines and puddles, dropping and melting, the camera and the click ray, and the cannon-es pieces the page relies on (integrator, damping, `setFromEuler`, `updateMassProperties`). Every constant carries the page line it comes from. Same function order and names in snake_case, same order of random draws (including the four three.js draws per created object), same floating-point operation order. Keep the two in step, and never change the page to make the port pass.
- Do not use `sum()` on floats inside the port: since Python 3.12 it uses compensated summation and stops matching the page's plain `+=` loops.
- The `PHYSICS` section is a re-implementation, not a port: cannon-es is a whole engine. It keeps cannon's integrator, damping, sleep rules, solver settings and friction bound, with its own box contacts, so it drifts from cannon-es after the first contact. `--selftest` holds it to the page's own physics-check: free fall, and cubes settling on the page's three seeds. Do not tune constants to pass a seed; say so instead.
- The `LOOK` section is the renderer, an approximation drawn per pixel from the page's material, light and tone-mapping numbers. The textures are baked tables, computed once from the page's own textures.
- Each terminal cell is an upper half block `▀`: foreground = top pixel, background = bottom pixel.
- On start 18 cubes drop 140 ms apart; a click drops one where the click ray meets the counter; `D` drops 8, `S` shakes, `C` clears, `Space` pauses, `R` restarts with the next seed. The page has no keys; Space, R and Q/Esc are the terminal's own.
- Everything that depends only on the terminal size is built once in `View`. The live loop is capped at 30 fps; with the counter full (70 cubes) it runs about 38 fps uncapped at 120 × 40, so keep that above 30.
- Two status lines sit at the top: `Ice Stack · 18 cubes · 18 puddles · t 12.0s`, then the keys.
- `--at T` runs the scene from 0 to T seconds in 1/30 s frames and prints one plain-text frame (no escape codes, one letter per cell from ` .,:-~=+*vxo%#&W@`) with the two status lines on top, sized to the terminal (`COLUMNS` and `LINES` win), and exits 0. It never touches terminal modes.
- The live view needs at least 40 × 14; below that it shows "Make the terminal at least 40x14." instead of drawing. A resize rebuilds the size tables and keeps the scene running.
- On every exit (`Q`, `Esc`, Ctrl+C or an error) the terminal is restored: input mode, mouse reporting off, cursor shown, alternate screen left.
- Change the look only when the project owner asks, one part at a time.

## Verification

Byte-compile the script, run the self-checks and the twin check, and print snapshots before committing:

```sh
PYTHONPYCACHEPREFIX="$TMPDIR/pycache" python3 -m py_compile icestack.py   # no __pycache__ in the repo
python3 -B icestack.py --selftest                                         # exit 0, 10 PASS lines
python3 -B icestack.py --selftest-control                                 # exit 1: gravity halved, free fall fails
node checks/js-twin.mjs                                                   # exit 0: --dump-setup, --dump-fall and --dump-melt 1720 match the page to 1e-9
node checks/js-twin.mjs --control                                         # exit 1: the page's SIZE nudged by 1e-7
COLUMNS=120 LINES=40 python3 -B icestack.py --at 12                       # exit 0: 2 status lines, then 38 rows of 120 characters
COLUMNS=30 LINES=10 python3 -B icestack.py --at 1                         # exit 0: "Make the terminal at least 40x14."
COLUMNS=120 LINES=40 python3 -B icestack.py --bench 150                   # frame rate: 18 cubes, then the counter full
```

`checks/js-twin.mjs` cuts the page's code out of `../../ThreeJS/ThreeJSIceStack/index.html` (relative to this repository) by section markers and named lines, and stops with exit 2 if the page or a piece is missing. If that code changes, port the change here and run the twin check again.

The live view, colours, keys and mouse only show in a real terminal, so ask the owner to run `python3 icestack.py` and confirm. Do not use screenshots or recordings unless the project owner explicitly authorizes that exact action in the current request.

## Repository safety

- Use `SUDARSHANCHAUDHARI <sunny.sudarshan@gmail.com>` for Git operations.
- Stage files explicitly; do not use `git add .`.
- Never commit `.env*`, credentials, private keys, host-local state, or generated caches.
- Visibility is not decided yet. Treat everything committed here as if it will be world-readable.
- Do not add GitHub Actions workflows.
