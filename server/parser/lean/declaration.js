/**
 * Top-level declaration keywords modeled as their own AST classes:
 * `LeanAbbrev`, `LeanStructure`, `LeanNotation`, `LeanInfixr`,
 * `LeanInfixl`, `LeanInfix`, `LeanPrefix`, `LeanPostfix`, `LeanInductive`,
 * `LeanInitialize`, `LeanMacroRules`, `LeanElabRules`.
 *
 * `LeanSyntax` (which extends `LeanDef`), as do `LeanInfixr`, `LeanInfixl`,
 * `LeanInfix`, `LeanPrefix`, and `LeanPostfix`. The other classes in this file
 * (`LeanAbbrev`, `LeanStructure`, `LeanInductive`, `LeanInitialize`,
 * `LeanMacroRules`) extend `LeanDef` directly. All of them thus inherit the
 * declaration machinery: the accessibility/attribute/assignment slots,
 * `strFormat` reprinting, `toJSON`, and the `insert_newline` handling that
 * keeps indented bodies from bubbling to `LeanModule`. `operator`/`pathToken` stay `def`/`Def`, matching the
 * existing contract under which every declaration subclass (`LeanLemma`,
 * `LeanClass`, `LeanInstance`, …) serializes under the JSON head `Def`.
 *
 * The class names are CamelCase; the base `func` getter lowercases the leading
 * letter, so single-word keywords (`abbrev`, `structure`, …) derive their
 * surface keyword for free. Rule declarations override `func` for snake_case.
 *
 * Base classes (the ones in `extends`) are imported from the modules that
 * define them; every other class is read from `Lean.classes` (`L.X`) at
 * call time, so the import graph follows the inheritance tree.
 */
import { LeanDef, LeanSyntax } from './decl.js';
import { Lean } from './base.js';

const L = Lean.classes;

export class LeanAbbrev extends LeanDef {
    static { this.register(); }
}

export class LeanAlias extends LeanDef {
    static { this.register(); }

    declarationFormat(keyword = this.func) {
        return super.declarationFormat(keyword, this.kwargs.accessibility);
    }
}

export class LeanStructure extends LeanDef {
    static { this.register(); }
}

export class LeanNotation extends LeanSyntax {
    static { this.register(); }
}

export class LeanInfixr extends LeanNotation {
    static { this.register(); }
}

export class LeanInfixl extends LeanNotation {
    static { this.register(); }
}

export class LeanInfix extends LeanNotation {
    static { this.register(); }
}

export class LeanPrefix extends LeanNotation {
    static { this.register(); }
}

export class LeanPostfix extends LeanNotation {
    static { this.register(); }
}

export class LeanInductive extends LeanDef {
    static { this.register(); }
}

export class LeanInitialize extends LeanDef {
    static { this.register(); }
}

export class LeanMacroRules extends LeanDef {
    static { this.register(); }
    get func() { return 'macro_rules'; }

    declarationFormat() {
        if (this.attribute || this.kwargs.accessibility) return super.declarationFormat();
        // A bare macro_rules starts its first clause on the next line.
        const body = this.assignment;
        const bare = body instanceof L.LeanDeclarationEquations && body.args[0] instanceof L.LeanCaret;
        return this.func + (bare ? '%s' : ' %s');
    }
}

export class LeanElabRules extends LeanMacroRules {
    static { this.register(); }
    get func() { return 'elab_rules'; }
}
