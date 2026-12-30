# CentOS OCR baseline

The dedicated system service `lemma-ocr` listens on 127.0.0.1:8765. It runs Node 22.23.5 with ONNX Runtime 1.16.3, two CPU threads, nice 15 and a 1,100 MiB limit. One inference runs at a time. Use an SSH tunnel for browser access. POST raw PNG or JPEG to /ocr, up to 10 MiB and 4 megapixels. Check the truncated flag on long outputs.

Run `bash scripts/ocr/stage.sh` from the checkout to reproduce the bundle under tmp/ocr-release. Set OCR_ONNX_SOURCE to the verified INT8 export directory if its location differs. Keep that directory private. The existing FastAPI deployer is separate.

## Measured on 2026-12-30 UTC

CentOS 7, kernel 3.10.0-957.21.3.el7.x86_64, glibc 2.17, two Xeon Platinum 8269CY vCPUs. Each PNG gets one warm-up followed by three sequential requests with a 128-token cap. Medians include image decoding, inference and token decoding. Loopback timings also include HTTP.

| Fixture | Tokens | Inference seconds | Loopback seconds | FP32 text match |
|---|---:|---:|---:|---|
| Trigonometric | 33 | 2.135 | 2.141 | Yes |
| Jacobian | 128 | 10.781 | 10.791 | No, truncated |
| Vector | 68 | 9.582 | 9.606 | Yes |

Peak process RSS was 711992 KiB. One additional Jacobian request with the default 512-token cap completed in 25.42 seconds at 260 tokens. The example JPEG returned in 2.18 seconds.

## Repeat after migration

Preserve /opt/lemma-ocr, the service account and /etc/systemd/system/lemma-ocr.service. Verify the same Node version, CPU resources and memory limit. Run on an idle server before changing runtime versions.

```sh
cd /opt/lemma-ocr
sha256sum -c SHA256SUMS
sha256sum SHA256SUMS
systemctl is-active lemma-ocr
curl -fsS http://127.0.0.1:8765/health
runuser -u lemma-ocr -- /usr/local/bin/node benchmark.mjs > linux3-baseline.json
curl -fsS -H 'Content-Type: image/png' --data-binary @case1.png http://127.0.0.1:8765/ocr > linux3-long.json
```

The baseline SHA256SUMS digest is `483f170be9126940bb5c9db87f6baf98c6b07d6e10b4026156a6a12e81a37762`. Compare token counts and text before comparing speed. Compute latency reduction as 100 × (old − new) / old. Repeat noisy results. The local raw records are tmp/ort-centos/centos7-baseline.json and centos7-long.json.
