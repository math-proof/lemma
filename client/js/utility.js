/**
 * Page/Vue helpers. Python-like polyfills (`format`, `isspace`, `ord`, `chr`, `zip`, …)
 * live in `py.js`; DOM/HTTP/Vue helpers live in `std.js`. Load order: py.js then std.js.
 */

// Bundled KaTeX entry (dist/vue/katex.js) — this file is served raw, so the
// import path is a built URL, not a bare npm specifier.
import { katex, renderMathInElement } from "../dist/vue/katex.js?v=2";

/** First path segment (e.g. `lean` for `/lean` or `/lean/`). Used in `/${user}/?lemma=…` links. */
function axiom_user() {
  if (typeof location === 'undefined' || !location.pathname) return '';
  var path = location.pathname.replace(/\/+$/, '') || '/';
  var m = path.match(/^\/([^\/]+)(?:\/.*|$)/);
  return m ? m[1] : '';
}

function textFocused(text, selectionStart) {
  var m = text.slice(selectionStart).match(/^[\w'!₀-₉]*/);
  if (m) selectionStart += m[0].length;
  var textForFocus = text.slice(0, selectionStart);
  return textForFocus.match(/(\w+)(?:\.[\w'!₀-₉]+)*$/)[0];
}

function find_and_jump(event, sections) {
  var self = event.target;

  var module = textFocused(self.value, self.selectionStart);
  console.log("module = " + module);
  var search;
  var indexOfDot = module.lastIndexOf(".");
  if (indexOfDot >= 0) {
    if (module.slice(indexOfDot + 1) == "apply") {
      module = module.slice(0, indexOfDot);
      module += "&apply=0";
    }
    search = `?lemma=${module}`;
  } else {
    if (sections.includes(module)) search = `?lemma=${module}`;
    else search = `?mathlib=${module}`;
  }

  if (event.ctrlKey) location.search = search;
  else {
    var { origin, pathname } = location;
    window.open(origin + pathname + search, "_blank");
  }
}

function getDisplayMode(latex) {
  var displayMode = null;
  if (latex.slice(0, 2) == "\\[" && latex.slice(-2) == "\\]") {
    latex = latex.slice(2, -2);
    displayMode = true;
  } else if (latex.slice(0, 2) == "\\(" && latex.slice(-2) == "\\)") {
    latex = latex.slice(2, -2);
    displayMode = false;
  }
  return { displayMode, latex };
}

function sanitizeLatexForKatex(latex) {
  // Lean inaccessible hyp names (a✝) are bare unicode; KaTeX needs \dagger / \ddagger.
  return String(latex)
    .replace(/‡/g, "\\ddagger")
    .replace(/[†✝]/gi, "\\dagger");
}

function render(latex) {
  try {
    var { displayMode, latex } = getDisplayMode(latex);
    if (displayMode !== null)
      return katex.renderToString(sanitizeLatexForKatex(latex), { throwOnError: true, displayMode });
  } catch (error) {
    console.log(error);
  }
}

const latex = {
  mounted(el, binding) {
    var { value: latex } = binding;
    if (latex) {
      var { block, inline } = binding.modifiers;
      var displayMode = null;
      if (block) displayMode = true;
      else if (inline) displayMode = false;
      if (displayMode === null) {
        var { displayMode, latex } = getDisplayMode(latex);
        if (displayMode === null) return;
      }
      katex.render(sanitizeLatexForKatex(latex), el, {
        displayMode,
        throwOnError: false,
        errorColor: "#ff0000",
      });
    } else {
      renderMathInElement(el, {
        delimiters: [
          { left: "$$", right: "$$", display: true },
          { left: "\\[", right: "\\]", display: true },
          { left: "$", right: "$", display: false },
          { left: "\\(", right: "\\)", display: false },
        ],
        throwOnError: false,
        errorColor: "#ff0000",
      });
    }
  },
};

latex.updated = function (el, binding) {
  if (binding.oldValue === binding.value) return;
  latex.mounted(el, binding);
};

if (typeof window !== "undefined") {
  window.axiom_user = axiom_user;
  window.textFocused = textFocused;
  window.find_and_jump = find_and_jump;
  window.getDisplayMode = getDisplayMode;
  window.render = render;
  window.latex = latex;
}

export { axiom_user, textFocused, find_and_jump, getDisplayMode, render, latex };
