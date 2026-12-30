"""CPU-only MOSS OCR service. Run directly to avoid importing the training package."""
import asyncio
import os
from contextlib import asynccontextmanager
from io import BytesIO
from pathlib import Path
from time import perf_counter

os.environ.update(HF_HUB_OFFLINE="1", CUDA_VISIBLE_DEVICES="-1")

import torch
from fastapi import FastAPI, HTTPException, Request
from fastapi.responses import FileResponse
from fastapi.staticfiles import StaticFiles
from PIL import Image, ImageOps
from starlette.middleware.trustedhost import TrustedHostMiddleware
from transformers import AutoModelForCausalLM

BASE = Path(__file__).resolve().parent
MODEL = Path(os.getenv("OCR_MODEL_DIR", BASE / "Hiro-MOSS-OCR-0.3B")).expanduser()
KATEX = Path(os.getenv("OCR_KATEX_DIR", BASE / "node_modules/katex/dist"))
MAX_BYTES = 10 * 1024 * 1024
MAX_PIXELS = 12_000_000


@torch.inference_mode()
def recognize(model, data):
    try:
        with Image.open(BytesIO(data), formats=["PNG", "JPEG", "WEBP", "BMP"]) as image:
            if image.width * image.height > MAX_PIXELS:
                raise HTTPException(413, "Please crop the image to 12 megapixels or less.")
            rgba = ImageOps.exif_transpose(image).convert("RGBA")
            rgb = Image.new("RGB", rgba.size, "white")
            rgb.paste(rgba, mask=rgba.getchannel("A"))
    except (OSError, ValueError, Image.DecompressionBombError) as exc:
        raise HTTPException(400, "Use a valid PNG, JPEG, WebP or BMP.") from exc
    start = perf_counter()
    text = model.generate(images=rgb, task="math", max_new_tokens=512)[0].strip()
    if text.startswith("$$") and text.endswith("$$"):
        text = text[2:-2].strip()
    return {"latex": text, "seconds": round(perf_counter() - start, 2)}


@asynccontextmanager
async def lifespan(app):
    if not (MODEL / "model.safetensors").is_file():
        raise RuntimeError(f"Missing weights in {MODEL}. See patch/ocr/README.md.")
    torch.set_num_threads(int(os.getenv("OCR_THREADS", "4")))
    app.state.lock = asyncio.Lock()
    app.state.model = AutoModelForCausalLM.from_pretrained(
        str(MODEL), local_files_only=True, trust_remote_code=True, dtype=torch.float32
    ).eval()
    try:
        yield
    finally:
        del app.state.model


app = FastAPI(lifespan=lifespan)
app.add_middleware(TrustedHostMiddleware, allowed_hosts=["localhost", "127.0.0.1"])
if KATEX.is_dir():
    app.mount("/katex", StaticFiles(directory=KATEX), name="katex")


@app.get("/health")
def health():
    return {"ready": True, "busy": app.state.lock.locked()}


@app.get("/")
def home():
    return FileResponse(BASE / "index.html")


@app.get("/example")
def example():
    return FileResponse(BASE / "example.jpg")


@app.post("/ocr")
async def ocr(request: Request):
    origin = request.headers.get("origin")
    if origin and origin != str(request.base_url).rstrip("/"):
        raise HTTPException(403)
    if app.state.lock.locked():
        raise HTTPException(429, "Recognition in progress. Try again shortly.")
    async with app.state.lock:
        data = bytearray()
        async for part in request.stream():
            if len(data) + len(part) > MAX_BYTES:
                raise HTTPException(413, "Please use an image under 10 MB.")
            data.extend(part)
        return await asyncio.to_thread(recognize, app.state.model, data)


if __name__ == "__main__":
    import uvicorn

    uvicorn.run(app, host="127.0.0.1", port=int(os.getenv("OCR_PORT", "8765")))
