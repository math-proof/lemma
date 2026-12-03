// KaTeX, conventionally imported (no global `katex` / `renderMathInElement`).
// Bundle-only module: vite resolves the bare "katex" specifiers.
import "katex/dist/katex.css";
import katex from "katex";
import renderMathInElement from "katex/contrib/auto-render";

export { katex, renderMathInElement };
