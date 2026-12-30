# Formula OCR on a Linux CPU

The FastAPI app serves the paste/upload page and a raw-image API on loopback.
Run it from this directory to avoid importing the parent training package or
shadowing Hugging Face Transformers with patch/transformers. Use one process
per model copy. Start with four CPU threads and allow several GiB of free RAM.

## Install

Use Python 3.12 on Linux x86-64. The first pip command selects the CPU build.
Node.js 22.12+ and npm are only needed to install the local KaTeX preview.

```sh
cd ~/github/lean/patch/ocr
python3.12 -m venv .venv
.venv/bin/python -m pip install --index-url https://download.pytorch.org/whl/cpu torch==2.10.0
.venv/bin/python -m pip install -r requirements.txt
npm ci --ignore-scripts --no-audit --no-fund
```

Copy the complete verified Hiro-MOSS-OCR-0.3B folder from Windows into this
directory, or fetch the same revision from Hugging Face on the Linux host.

```sh
.venv/bin/hf download PatSnap/Hiro-MOSS-OCR-0.3B --revision f833fe46fac16d19855670e83f1010dff7758688 --local-dir Hiro-MOSS-OCR-0.3B
```

The server runs offline and executes the model's custom Python code. Only use
a trusted snapshot. Keep the weights outside Git. Set OCR_MODEL_DIR to an
absolute path to use another local copy. OCR_KATEX_DIR can point to an
existing KaTeX dist directory. Without KaTeX the raw LaTeX output still works.

## Start

Run `.venv/bin/python server.py` in the foreground or use this user service
for the default checkout path. Do not start both on the same port.

```sh
mkdir -p ~/.config/systemd/user
cp moss-ocr.service ~/.config/systemd/user/
systemctl --user daemon-reload
systemctl --user enable --now moss-ocr
journalctl --user -u moss-ocr -n 30
```

Override OCR_MODEL_DIR, OCR_PORT or OCR_THREADS in ~/.config/moss-ocr.env
using one KEY=value per line. Restart with `systemctl --user restart moss-ocr`.
For unattended operation the host must keep the user service manager running
after logout. To stop the service use `systemctl --user disable --now moss-ocr`.

## Verify

```sh
curl -fsS http://127.0.0.1:8765/health
curl -fsS -H 'Content-Type: image/jpeg' --data-binary @example.jpg http://127.0.0.1:8765/ocr
```

POST /ocr accepts raw PNG, JPEG, WebP or BMP bytes up to 10 MiB and 12 MP.
It returns JSON with latex and seconds (model time). A busy worker returns
429. Invalid images return 400 and oversized inputs return 413. Generation
is capped at 512 tokens. GET /health reports ready and busy after startup.

The API has no authentication. Keep it on loopback. For browser testing,
run `ssh -N -L 18765:127.0.0.1:8765 user@server` on your workstation and open
http://127.0.0.1:18765/ . This avoids the Windows demo on port 8765.
For the Lean site, have the authenticated backend send raw image bytes
to the loopback endpoint. Enforce rate and upload limits before forwarding.

The bundled example.jpg is test_10016.jpg from the Hiro-MOSS-OCR project
(moss_ocr/static/img_examples/math). See LICENSE-example for the upstream license.
