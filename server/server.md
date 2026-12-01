# Node server (`server/app.mjs`)

## Run

```bash
npm install
npm start
```

Open:

`http://127.0.0.1/lean/?lemma=Tensor.DotSoftmaxAdd_Mul_Infty.eq.Stack_DotSoftmax`

Static assets: `/lean/static/...` (served from `./static`).

### What runs in Node

- Resolves `module` → `Lemma/<path>.lean`.
- Builds the `render` Vue payload via **`server/lean/compiler/index.mjs`** (JS `compile()` + `render2vue.mjs`; falls back to regex stub when parse fails).
- Renders **`server/views/lemma.ejs`**.

See **`server/lean/compiler/README.md`** for details.

---

## Environment

| Variable | Default | Meaning        |
|----------|---------|----------------|
| `PORT`   | `80`    | Listen port    |
