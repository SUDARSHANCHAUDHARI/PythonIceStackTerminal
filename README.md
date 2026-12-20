# PythonIceStackTerminal

**Web version:** https://icestack-three.sudarshantechlabs.com

**Project page:** https://icestack-py.sudarshantechlabs.com

![License: MIT](https://img.shields.io/badge/license-MIT-green) ![Python 3](https://img.shields.io/badge/python-3-blue) ![Terminal](https://img.shields.io/badge/platform-terminal-lightgrey)

> Frosted ice cubes drop onto a walnut kitchen island, tumble and stack, melt over 45 to 75 seconds, and leave puddles that dry over 8 seconds. It draws a truecolour picture with upper-half blocks (two pixels per cell) in a full-screen terminal.

PythonIceStackTerminal is the terminal version of the Ice Stack page. The program shows the room photo around and below the island, the walnut worktop strips and the white tiled base, three stools with legs and foot rings, sun shadows, cube shadows, and wet patches. The cubes are rendered as frosted, blue-tinted glass. It is a single Python file with no dependencies, for anyone who wants a moving ice stack picture in a terminal window.

## Overview

`icestack.py` ports the page's own scene logic line for line from its twin, [ThreeJSIceStack](https://github.com/SUDARSHANCHAUDHARI/ThreeJSIceStack): the seeded generator, the frost normal map, the puddles, dropping, shaking, clearing, melting and drying, the camera and the click ray. `checks/js-twin.mjs` checks all of that against the page. Two parts are re-implemented, not ported: the physics (the page uses the cannon-es engine) and the renderer (there is no three.js in Python). See How It Works.

## Features

- 18 cubes drop 140 ms apart on start, as on the page.
- The camera drifts slowly from side to side.
- Two status lines sit on top: Line 1 shows "Ice Stack · N cubes · M puddles · t …s · fps". Line 2 shows the page's hint (L75) when it fits, then the key list.
- Click (left button) drops a cube where the click ray meets the counter.
- `D` drops 8 cubes, one every 120 ms.
- `S` shakes, which wakes every cube and kicks it up.
- `C` clears, removing every cube; their puddles stay and dry.
- `Space` pauses or resumes.
- `R` restarts with the next seed.
- `Q` or `Esc` quits.
- The program follows the terminal size and handles resize. Below 40x14 a "Make the terminal at least 40x14." message shows.
- A snapshot mode (`--at`) prints one plain-text frame and exits, with the size settable through `COLUMNS` and `LINES`.

## Usage

```sh
git clone https://github.com/SUDARSHANCHAUDHARI/PythonIceStackTerminal.git
cd PythonIceStackTerminal
python3 icestack.py
```

The picture fills the terminal and follows it when you resize the window. Quit with `Q`, `Esc` or `Ctrl-C`; the terminal is restored on the way out. Tip: shrink the terminal font (`Cmd -`) for more detail.

## Keys

- Mouse click on the counter: drops a cube where the click ray meets the counter
- `D` drop 8, one every 120 ms
- `S` shake, which wakes every cube and kicks it up
- `C` clear, removing every cube; their puddles stay and dry
- `Space` pause and resume
- `R` restart
- `Q` or `Esc` quit

## Options

- `--seed N`: random seed (default 977)
- `--at T` prints one plain-text frame (no colour codes) at `T` seconds and exits. Each cell becomes a letter from ` .,:-~=+*vxo%#&W@` by brightness. Handy for a quick look or a test:

  ```sh
  python3 icestack.py --at 12
  ```

- The frame size follows the terminal. Set `COLUMNS` and `LINES` to pick a size, for example `COLUMNS=120 LINES=40 python3 icestack.py --at 12`. The smallest size is 40 × 14.
- `--selftest` runs the self-checks, `--selftest-control` runs the same checks with gravity halved, `--dump-setup`, `--dump-fall`, and `--dump-melt FRAMES` print the numbers the twin check compares (see Checks).

## Requirements

- Python 3, standard library only. Nothing to install.
- A terminal with truecolor (24-bit) support, such as iTerm2, Kitty, WezTerm, Ghostty or Windows Terminal.
- The keys and mouse need a POSIX terminal (macOS or Linux). Elsewhere the scene runs without them.

## How It Works

- **Scene logic.** The `PAGE` section (down to `END PAGE`) is the page's pure logic in Python: the seeded Park-Miller generator physics-check uses; frostNormalMap: the Float32Array height field and the Uint8ClampedArray rounding, with V8's Math.hypot ported; spillGeo outlines and makePuddle; dropCube: size, start pose, cannon's setFromEuler, spin, mass, life; removeCube, dropRandom and its timers, shake, clear; the loop's melt, refit (including cannon's updateMassProperties AABB quirk) and puddle growth and drying; the MAX_CUBES removal and the status text; camera distance, position and drift, projection, and the click ray to y = 0; `checks/js-twin.mjs` runs the page's own code next to it and compares them.
- **Physics.** The solver and contacts were re-implemented. The program follows cannon-es's method: the same integrator, damping, and sleep rules; SPOOK Gauss-Seidel with the same parameters, friction rows before contact rows, and cannon's friction bound; its own contact generation: a box-box separating-axis test over 15 axes with face clipping and edge-edge contacts, and box-plane contacts for the counter and the four walls. Because the contacts are its own, it drifts from cannon-es after the first contact. It passes the page's own settle test on the page's three seeds (977, 1954, 2931). On 20 extra seeds one (seed 19) still creeps at 0.13 units/s against the 0.1 bound, where cannon-es passes all 20.
- **Renderer.** The renderer was re-implemented. It draws per pixel from the page's numbers: ray-traced worktop, base, seats, rounded-box cubes and floor (the GroundedSkybox flat floor); legs and rings as depth-tested lines; HDR irradiance plus the sun, with clear-coat Fresnel on wood and tiles; ice: Schlick Fresnel at ior 1.31, clear coat, env 1.6, the frost normal map, the background through the cube attenuated by att^(0.7·size/0.35), and a GGX sun glint; puddles from the ported outlines, clipped as L484-489, with water Fresnel and env 1.4; sun shadows from the island and the seats, by one ray per pixel; cube shadows on the worktop; NeutralToneMapping with exposure 1.05, then the sRGB transfer; and the photo shown with no tone mapping, as the page's skybox material.
- **Baked tables.** Baked tables, each computed once by a scratch script from the page's own textures: Room: brown_photostudio_04_4k.jpg below the horizon to 68°, 540x102 cells, averaged in linear light. Stored as luma per cell plus chroma per 2x2 cells, row deltas, zlib and base64 (about 57 KB). Light: brown_photostudio_04_1k.hdr.b64.txt decoded as RGBELoader does. My decode matched hdr-check.mjs (peak 12.6, median 0.539 on both). Stored as a 32x16 radiance table and six-axis cosine irradiance. Walnut: plank_flooring_04_diff_2k.jpg as 512 column colours across one repeat. Tiles: long_white_tiles_diff_2k.jpg as a mean colour times 128 column and 128 row brightness factors.
- **Speed.** At 120 × 40 on an M4 Pro, uncapped: about 95 fps with the page's 18 cubes and 38 fps with the counter full (70 cubes). The live program is capped at 30 fps.
- **Stools.** The page's code multiplies the dark walnut map by 0xd9b485, which can only darken it, so the stools here are dark brown. The page's committed screenshot shows light tan stools; the terminal follows the code.

## Checks

```sh
python3 -B icestack.py --selftest            # exit 0: seeded(1), free fall, settle seed 1, 2, 3, stack of three, centre click, melt and dry, frost normals, tone mapping
python3 -B icestack.py --selftest-control    # exit 1: gravity halved to -4.91, the checks must fail
node checks/js-twin.mjs                   # exit 0: --dump-setup, --dump-fall, --dump-melt 1720
node checks/js-twin.mjs --control         # exit 1: the page's SIZE is nudged by 1e-7, the comparison must fail
COLUMNS=100 LINES=30 python3 -B icestack.py --at 12
```

`checks/js-twin.mjs` needs the twin checked out at `../../ThreeJS/ThreeJSIceStack` and Node 18 or newer.

## Tech Stack

- **Language**: Python 3, standard library only — no `pip install`, no `requirements.txt`
- **Rendering**: 24-bit ANSI escape codes, one upper half block `▀` per cell with separate top and bottom colours
- **Input**: `termios` and `tty` for cbreak-mode keys and SGR mouse reports, both optional — without them (Windows) the scene runs without keys
- **Maths**: Park-Miller random numbers, rigid-body dynamics (separating-axis box contacts, a Gauss-Seidel solver), ray casting, Schlick and GGX shading, three.js Neutral tone mapping, ported or matched to the three.js twin
- **Build**: none

## License

MIT © 2026 Sudarshan Kishor Chaudhari (SudarshanTechLabs) — see [LICENSE](LICENSE).

---

## About

I'm Sudarshan Kishor Chaudhari, a Senior Quality Engineer, Test Automation specialist, and AI systems builder based in Bangkok, Thailand.

I have 13+ years of experience in software quality engineering, working across SaaS, fintech, gaming, web, mobile, cloud, and digital signage platforms. My background combines hands-on test automation with QA leadership, test strategy, CI/CD, release quality, production investigation, and cross-platform validation.

Alongside my professional QA career, I run [SudarshanTechLabs](https://sudarshantechlabs.com/), my independent engineering and product lab where I design, build, test, and ship software across Android, web, AI, cybersecurity, developer tooling, and cross-platform applications.

### What I work on

- ⚙️ **Quality Engineering & Test Automation** — Playwright, Selenium, Cypress, Appium, API testing, automation frameworks, end-to-end testing, CI/CD, release gates, GitHub Actions, risk-based testing, and production validation
- 🤖 **AI Systems & Automation** — AI agents, multi-agent orchestration, MCP servers, AI-assisted QA, prompt tooling, developer workflows, automation systems, and Claude Code plugins
- 📱 **Mobile & Cross-Platform Applications** — Android applications built with Kotlin and Jetpack Compose, Google Play releases, automated build and publishing pipelines, and cross-platform development spanning iOS, web, Windows, and macOS
- 🌐 **Web Applications & Platforms** — Full-stack applications using Next.js, TypeScript, Firebase, Cloudflare, REST APIs, and modern web infrastructure
- 🛠️ **Developer Tooling & CLI Engineering** — Rust, Python, TypeScript, CLI utilities, multi-repository tooling, build automation, release tooling, and engineering productivity systems
- 🛡️ **Cybersecurity & Observability** — Threat detection, log analysis, security auditing, vulnerability assessment, monitoring, and security-focused developer tools
- 📺 **Digital Signage & Device Platforms** — Content validation, playback testing, device compatibility, production investigation, monitoring, and QA across diverse hardware and operating-system environments

My work sits at the intersection of quality engineering, automation, AI, and software development. I approach products with a QA mindset from the beginning: understanding failure modes, designing for testability, automating repetitive work, and building release confidence into the engineering process.

Through SudarshanTechLabs, I also build products and tools from idea to production, covering architecture, development, testing, CI/CD, automation, monitoring, and ongoing maintenance.

🌐 [sudarshantechlabs.com](https://sudarshantechlabs.com/) · 💼 [LinkedIn](https://linkedin.com/in/sudarshan-chaudhari) · 🐙 [GitHub](https://github.com/SUDARSHANCHAUDHARI) · ✉️ [sunny.sudarshan@gmail.com](mailto:sunny.sudarshan@gmail.com)
