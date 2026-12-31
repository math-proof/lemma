<template>
    <div v-finish class="lemma-page" @click.left.stop=click_left @keydown=keydown>
        <form name=form spellcheck=false method=post :action=action>
            <input type=hidden name=module :value=module />
            <input type=hidden name=imports :value=JSON.stringify(imports) />
            <input type=hidden name=declaration :value=JSON.stringify(self.declaration) />
            <input type=hidden name=open :value=JSON.stringify(open) />
            <input type=hidden name=set_option :value=JSON.stringify(set_option) />
            <input type=hidden name=date :value=JSON.stringify(date) />
            <declaration v-for="lean, index in self.declaration" :lean=lean :index=index />
            <lemma v-for="row, index in self.lemma" :wrapper=row.wrapper :comment=row.comment :attribute=row.attribute :accessibility=row.accessibility :name=row.name :instImplicit=row.instImplicit :strictImplicit=row.strictImplicit :implicit=row.implicit :explicit=row.explicit :given=row.given :default=row.default :imply=row.imply :proof=row.proof :proofOpen="!!self.proofOpen[index]" :index=index />
        </form>

        <template v-if="meta.error.length != 0">
            <br><br>
            <h3>Error Information</h3>
        </template>

        <div v-for="err of meta.error">
            <h5>{{err.type}}:</h5>
            <p class="pre-wrap warning"><DiagnosticText :text="err.info" /></p>
            <h5>code:{{ err.line }}:{{ err.col }}</h5>
            <p class="pre-wrap error"><DiagnosticText :text="err.code" /></p>
            <hr>
        </div>

        <div class=bottom-line>
            <p class="right">
                <a :href=href_switch><span class=date>Created on {{date.created}}</span></a>
                <br>
                <span v-if=date.updated class=date>Updated on {{date.updated}}</span>
            </p>
            <p class="left">
            </p>
        </div>
    </div>
</template>

<script setup>
import { h, shallowRef, toDisplayString } from 'vue'
import lemma from "./lemma.vue"
import declaration from "./declaration.vue"
import Vue from "../js/vue.js";
import { form_post } from "../js/http.js";
import { mounted, click_left as clickLeftDocument, fetch_lemma } from "../js/lemma.js";
import { flattenOpens } from "../js/codeMirrorEditor.js";
import { tactics } from "../js/lean-tactics.js";

console.log("import render.vue");

const props = defineProps([
	'imports',
	'open',
	'set_option',
	'declaration',
	'lemma',
	'meta',
	'module',
	'date',
]);

const $emit = defineEmits(['update:module']);

const sorrySources = new Map();
function DiagnosticText({ text }) {
    const module = props.module;
    if (!module || typeof text !== 'string' || !text.includes('sorryAx'))
        return toDisplayString(text);

    if (!sorrySources.has(module))
        sorrySources.set(module, { source: shallowRef(), pending: null, retryAt: 0 });
    const entry = sorrySources.get(module);
    function resolveSource() {
        if (entry.source.value || Date.now() < entry.retryAt) return entry.source.value;
        return entry.pending ??= fetch('/lean/api/sorry.json?module=' + encodeURIComponent(module))
            .then(async response => {
                if (!response.ok) throw new Error(response.statusText);
                const result = await response.json();
                const url = result?.href && new URL(result.href, location.href);
                entry.source.value = url?.origin === location.origin ? result : null;
                return entry.source.value;
            })
            .catch(() => { entry.source.value = null; })
            .finally(() => {
                entry.pending = null;
                if (!entry.source.value) entry.retryAt = Date.now() + 3000;
            });
    }
    async function activate(event) {
        event.stopPropagation();
        if (entry.source.value) return;
        event.preventDefault();
        const source = await resolveSource();
        if (source && module === props.module) location.assign(source.href);
    }
    const source = entry.source.value;
    return text.split(/(\bsorryAx\b)/).map((part, index) =>
        !(index % 2) ? part : source === null
            ? h('span', { onMouseenter: resolveSource }, part)
            : h('a', {
            href: source?.href,
            tabindex: 0,
            title: source ? `${source.module}:${source.line}` : 'Find sorry source',
            style: { cursor: 'pointer', textDecoration: 'underline' },
            onMouseenter: resolveSource,
            onFocus: resolveSource,
            onClick: activate,
            onKeydown(event) {
                if (event.key === 'Enter' && !source) activate(event);
            },
        }, part));
}

const self = new Vue({
	props,
	$emit,

	data() {
        const PartialOrder = {
            Preorder: [],
        };
        const Mul = [];
        const Div = [];
        const Add = [];
        const Sub = [];
        const Neg = [];
        const Inv = [];
        const Zero = [];
        const One = [];
        const Min = [];
        const Max = [];
        const Ord = [];
        const Semigroup = {Mul};
        const AddSemigroup = {Add};
        const MulZeroClass = {Mul, Zero};
        const MulOneClass = {One, Mul};
        const Monoid = {
            // typeclass for: Complex, Real, Rational, Integer with supported operators +-* 
            Semigroup,
            MulOneClass,
        };
        const AddMonoid = {
            AddSemigroup,
            AddZeroClass: [],
        };
        const CommMagma = {Mul};
        const AddCommMagma = {Add};
        const CommMonoid = {
            Monoid, 
            CommSemigroup : {
                Semigroup, 
                CommMagma,
            },
        };
        const LeftDistribClass = {Mul, Add};
        const RightDistribClass = {Mul, Add};
        const Distrib = {
            Mul, Add, 
            LeftDistribClass, // Distrib.leftDistribClass
            RightDistribClass, // Distrib.rightDistribClass
        };
        const SemigroupWithZero = {Semigroup, MulZeroClass};
        const MulZeroOneClass = {MulOneClass, MulZeroClass};
        const MonoidWithZero = {
            Monoid,
            MulZeroOneClass,
            SemigroupWithZero,
        };
        const CommMonoidWithZero = {
            // Nat/Int
            CommMonoid, 
            MonoidWithZero,
        };
        const AddMonoidWithOne = {
            NatCast: [], 
            AddMonoid, 
            One,
        };
        const SubNegMonoid = {
            AddMonoid, 
            Neg, 
            Sub,
        }
        const AddGroup = {SubNegMonoid};
        const AddCommMonoid = {
            AddMonoid, 
            AddCommSemigroup: {
                AddSemigroup,
                AddCommMagma,
            }
        };
        const AddCommGroup = {
            AddGroup, 
            AddCommMonoid,
        };
        const AddCommMonoidWithOne = {
            AddMonoidWithOne, 
            AddCommMonoid,
        };
        const NonUnitalNonAssocSemiring = {
            AddCommMonoid, 
            Distrib, 
            MulZeroClass
        };
        const NonUnitalSemiring = {NonUnitalNonAssocSemiring, SemigroupWithZero};
        const NonAssocSemiring = {NonUnitalNonAssocSemiring, MulZeroOneClass, AddCommMonoidWithOne};
        const Semiring = {NonUnitalSemiring, NonAssocSemiring, MonoidWithZero};
        const CommSemiring = {
            Semiring, 
            CommMonoid,
        };
        const AddGroupWithOne = {
            IntCast: [], 
            AddMonoidWithOne, 
            AddGroup,
        };
        const NonUnitalNonAssocRing = {
            AddCommGroup, 
            NonUnitalNonAssocSemiring
        };
        const NonUnitalRing = {
            NonUnitalNonAssocRing, 
            NonUnitalSemiring
        };
        const AddCommGroupWithOne = {
            AddCommGroup, 
            AddGroupWithOne, 
            AddCommMonoidWithOne,
        };
        const NonAssocRing = {
            NonUnitalNonAssocRing, 
            NonAssocSemiring,
            AddCommGroupWithOne,
        };
        const Ring = {
            Semiring,
            AddCommGroup, 
            AddGroupWithOne,
            NonUnitalRing, //Ring.toNonUnitalRing
            NonAssocRing, // Ring.toNonAssocRing
        };
        const DivInvMonoid = {
            Monoid, 
            Inv,
            Div,
        };
        const Nontrivial = [];
        const GroupWithZero = {
            MonoidWithZero, 
            DivInvMonoid,
            Nontrivial,
        }
        const IsStrictOrderedRing = {
            IsOrderedCancelAddMonoid: [], 
            ZeroLEOneClass : [], 
            Nontrivial,
        };
        const DivisionSemiring = {
            Semiring, 
            GroupWithZero,
        };
        const NonUnitalCommRing = {
            NonUnitalRing,
            NonUnitalNonAssocCommRing: {
                NonUnitalNonAssocRing, 
                NonUnitalNonAssocCommSemiring: {
                    NonUnitalNonAssocSemiring, 
                    CommMagma,
                }
            }
        };
        return {
            proofOpen: (this.lemma || []).map(row => !!(row && row.proof)),
        	renderLean: [],
            refresh: false,
            action: '',
            sections: [],
            typeclass: {
                // typeclass for: Complex, Real, Rational with supported operators +-*/
                Field : {
                    // typeclass for: Complex, Real, Rational, Integer with supported operators +-*
                    CommRing: {
                        Ring, 
                        CommMonoid,
                        CommSemiring, // CommRing.toCommSemiring
                        AddCommGroupWithOne,// CommRing.toAddCommGroupWithOne
                        NonUnitalCommRing, // CommRing.toNonUnitalCommRing
                    },
                    DivisionRing: {
                        Ring, 
                        DivInvMonoid,
                        DivisionSemiring, // DivisionRing.toDivisionSemiring
                    },
                    // Field.toSemifield
                    Semifield: {
                        CommSemiring, 
                        DivisionSemiring, // commutative DivisionSemiring, without operator -
                        CommGroupWithZero: {
                            CommMonoidWithZero, 
                            GroupWithZero,
                            // CommGroupWithZero.toDivisionCommMonoid
                            DivisionCommMonoid: {
                                DivisionMonoid: {
                                    DivInvMonoid,
                                    InvolutiveInv: {Inv},
                                },
                                CommMonoid,
                            }, 
                        },
                    }
                },
                LinearOrderedCommRing: {
                    // typeclass for: Real, Rational, Integer with supported operators +-*<>≤≥ 
                    StrictOrderedRing: {
                        Ring, 
                        OrderedAddCommGroup: {
                            AddCommGroup, 
                            PartialOrder,
                        },
                    }, 
                    LinearOrder: {
                        PartialOrder,
                        Min, Max, Ord,
                    },
                    CommMonoid,
                },
                // typeclass for: Integer, Natural with supported operators +-*<>≤≥ 
                IntegerRing:[], 
                FloorRing: [],
                Inhabited: [],
                GetElem: [],

                Decidable: [],
                DecidableEq: [],
                DecidablePred: [],
                DecidableRel: [],
                LE: [], 
                LT: [],
                // functions
                KroneckerDelta: [],
            },
            tactics,
            selectedIndex: [],
            ext: 'lean',
            prequisite: {
                Mathlib: {
                    'Mathlib.Tactic': true,
                },
                sympy: {},
                stdlib: {},
                linter: {},
                open: {
                    list: {},
                    dict: {},
                },
            },
        };
    },

    computed: {
        typeclasses() {
            var keys = new Set();
            const queue = new Deque([this.typeclass]);
            while (!queue.isEmpty()) {
                var item = queue.shift();
                if (typeof item === "string") 
                    keys.add(item);
                else {
                    for (var [key, value] of Object.entries(item)) {
                        keys.add(key);
                        if (value.isArray)
                            queue.push(...value);
                        else
                            queue.push(value);
                    }
                }
            }
            return [...keys];
        },

        submodules() {
            return this.imports.flatMap(imp => {
                var m = imp.match(/^Lemma\.(.+)/); 
                return m? [m[1]] : [];
            });
        },

        json() {
            return this.$parent.$data;
        },

        initial_line() {
            var {imports, open, set_option} = this;
            return imports.length + open.length + set_option.length;
        },

        regexp_section() {
            return new RegExp(this.sections.join('|'));
        },

        open_sections() {
            return flattenOpens(this.open);
        },

        theorem() {
            return this.lemma.back();
        },

        user() {
            return axiom_user();
        },

        hash() {
        	var hash = location.hash;
        	if (hash){
        		return hash.slice(1);
        	}
        },

        href_switch() {
			var {protocol, host, pathname, search, hash} = location;
            if (pathname.match(/\/lean\//)) {
                pathname = '/py/';
                const params = new URLSearchParams(search);
                const module = params.get('lemma') ?? params.get('module');
                if (module !== null) {
                    params.delete('lemma');
                    params.set('module', module.replaceAll("'", '')
                        .replace(/(?<=[.\/\\])(in|is)(?=[.\/\\])/g, m => m.capitalize()));
                    search = '?' + params.toString();
                }
            }
			return `${protocol}\/\/${host}${pathname}${search}${hash}`;
        },
    },

    async mounted() {
        form_post('request/sections').then(sections => {
            this.sections = sections;
        });

        mounted(this);
        var {module} = this;
        if (this.lemma.any(lemma => this.heed_update(lemma)) && !getParameterByName('new')) {
            // Non-blocking: first paint stays on given/imply latex; Lean echo fills proof latex in background.
            this.echo(module).catch(err => console.error('[echo]', err));
        }

        if (!this.meta || typeof this.meta !== 'object' || Array.isArray(this.meta))
            this.meta = {error: []};
        else if (!Array.isArray(this.meta.error))
            this.meta.error = [];
        var {error} = this.meta;
        var sorry = [];
        for (var err of reversed(error)) {
            var {line, col, info} = err;
            if (info == "declaration uses `sorry`")
                sorry.push(err);
            else
                this.highlight(line, col, info);
        }
        if (sorry.length) {
            this._sorryErrors = sorry;
            this.highlight_sorry_errors();
        }

        var {hash} = location;
        if (hash) {
            hash = hash.slice(1).decodeURI();
            if (!this.apply_location_hash()) {
                switch (hash) {
                case 'window.close':
                    var count = 0;
                    while (!count) {
                        sleep(1);
                        var sql = `
SELECT
    count(*) as count
FROM
    axiom.lemma
where
    module = "${module}" and json_length(lemma) > 0`;
                        console.log(sql);
                        var [{count}] = await form_post('request/execute', {sql, resultType: 1});
                    }
                    window.close();
                    break;
                }
            }
        }
        else
            this.focus_main_proof_when_ready();
    },

    methods: {
        proofSteps(proof) {
            if (!proof)
                return null;
            var steps = proof.by || proof.calc || (proof.isArray ? proof : null);
            return steps && steps.length ? steps : null;
        },

        /** True when Echo has already stored LaTeX on this lemma. */
        proofHasStoredLatex(lemma) {
            var steps = this.proofSteps(lemma && lemma.proof);
            return !!steps && steps.some(step => step && step.latex);
        },

        heed_update(lemma) {
            var steps = this.proofSteps(lemma && lemma.proof);
            if (!steps)
                return false;
            // A sibling lemma may be the only one Echo filled. Callers that
            // already saw stored LaTeX must not treat this lemma as missing.
            if (steps.some(step => step && step.latex))
                return false;
            for (var step of steps) {
                if (!step) continue;
                // `let`/`set` bind local definitions; Echo never fills their latex.
                if (/^\s*(let|set)\b/.test(step.lean || '')) continue;
                return true;
            }
            return false;
        },

        leanSourceCode(index) {
            var {module} = this;
            if (!module)
                module = getParameterByName('module') || getParameterByName('lemma');
            var path = module.replace(/[.]/g, '/');
            // Namespace only: Lemma is a repo folder, not part of the module name.
            if (/^Lemma\//.test(path)) return `${path}.lean`;
            return `Lemma/${path}.lean`;
        },

        lemmaName(index) {
            var {name} = this.lemma[index];
            var {module} = this;
            if (name != 'main')
                module += '.' + name.replace(/'+$/, '');
            return module;
        },

        async lean() {
            var {module} = this;
            var code = await this.piece_together(`
with topology as (
    WITH RECURSIVE dependencies AS (
        SELECT
            module,
            0 as depth
        FROM
            axiom.lemma
        WHERE
            module = "${module}"
        UNION ALL
        SELECT
            SUBSTRING(jt.module, LOCATE('.', jt.module) + 1),
            dependencies.depth + 1
        FROM
            dependencies
            JOIN axiom.lemma as _t using(module)
            CROSS JOIN JSON_TABLE(
                _t.imports,
                '$[*]' COLUMNS (module text PATH '$')
            ) AS jt
        WHERE
            jt.module LIKE 'Lemma.%'
    )
    SELECT
        module,
        max(depth) as depth
    FROM
        dependencies
    where 
        module != "${module}"
    group by module
)
select * from topology
JOIN axiom.lemma as _t using(module)
order by depth desc`);
            return code.join("\n\n");
        },

        async piece_together(sql, axiom) {
            console.log(sql);
            var topology = await form_post('request/execute', {sql, resultType: 1});
            for (var obj of topology) {
                var {module, imports, lemma, open, declaration} = obj;
                Object.assign(
                    obj, 
                    {
                        imports: JSON.parse(imports),
                        lemma: JSON.parse(lemma),
                        open: JSON.parse(open),
                        declaration: JSON.parse(declaration)
                    }
                );
            }
            topology.push({
                module: this.module,
                imports: this.imports,
                lemma: deepCopy(this.lemma, ['think', 'final']),
                open: this.open,
                declaration: this.declaration
            });
            await this.fetch_lemma_sequentially(topology, axiom);
            if (axiom)
                topology.pop();
            return [await this.fetch_prequisite(topology, axiom), ...this.fetch_dependency(topology)];
        },

        apply_location_hash(tries = 0) {
            var raw = location.hash;
            if (!raw)
                return false;
            var hash = raw.slice(1).decodeURI();
            if (hash === "window.close")
                return false;

            // Formula anchor from search results: #<lemmaIndex>:<section>:<latexId>
            var formula = hash.match(/^(\d+):(given|imply|proof)(?::(\d+))?$/);
            if (formula) {
                var lemmaIndex = parseInt(formula[1]);
                var section = formula[2];
                var latexId = formula[3] != null ? parseInt(formula[3]) : 0;
                var found = this.lemma?.[lemmaIndex];
                if (!found) {
                    if (tries < 120) {
                        this.$nextTick(() => {
                            requestAnimationFrame(() => this.apply_location_hash(tries + 1));
                        });
                        return true;
                    }
                    return false;
                }
                if (section === "proof") {
                    if (tries === 0)
                        this.demand_proof(lemmaIndex);
                    if (!found.proof) {
                        if (tries < 120) {
                            this.$nextTick(() => {
                                requestAnimationFrame(() => this.apply_location_hash(tries + 1));
                            });
                            return true;
                        }
                        return false;
                    }
                }
                return this.focus_formula(lemmaIndex, section, latexId);
            }

            var [linePart, colPart] = hash.split(":");
            var line, col, end;
            var index;

            if (linePart.isInteger) {
                line = parseInt(linePart);
                if (colPart != null && colPart !== "")
                    col = parseInt(colPart);
            } else if ((index = this.lemma.findIndex(lem => lem.name == linePart)) >= 0) {
                // #lemmaName → that lemma's name, selected and scrolled into view
                return this.focus_lemma_name(index, tries);
            } else {
                var [indices] = this.regexp2indices(linePart.replace(/\./g, "\\."));
                if (!indices) {
                    // Proof text may hold the anchor; demand it rather than scanning on load.
                    if (tries === 0 && this.lemma.any(l => !l.proof))
                        this.fetch_proof(this.module).catch(err => console.error('[fetch_proof]', err));
                    if (tries < 120 && this.lemma.any(l => !l.proof)) {
                        this.$nextTick(() => {
                            requestAnimationFrame(() => this.apply_location_hash(tries + 1));
                        });
                        return true;
                    }
                    return false;
                }
                if (indices[1] === 'proof')
                    this.demand_proof(indices[0]);
                line = this.indices2line(indices);
                var offset = indices[indices.length - 1];
                var leanNode = getitem(this.lemma, ...indices.slice(0, -1));
                var textLine = leanNode?.lean?.split("\n")[offset] ?? "";
                var start = textLine.indexOf(linePart);
                if (start < 0) {
                    var m = textLine.match(new RegExp("\\b" + linePart.replace(/\./g, "\\.") + "\\b"));
                    if (m)
                        start = m.index;
                }
                if (start >= 0) {
                    col = start;
                    end = start + linePart.length;
                }
            }

            if (!line)
                return false;

            // Wait for CodeMirror leaf + editor (createEditor is async via ensureCodeMirror)
            var pathIdx = this.line2indices(line);
            var cmLine = pathIdx.pop();
            if (cmLine != null) {
                var cm = getitem(this.renderLean, ...pathIdx);
                if (!cm || !cm.editor) {
                    if (tries < 180) {
                        this.$nextTick(() => {
                            requestAnimationFrame(() => this.apply_location_hash(tries + 1));
                        });
                        return true;
                    }
                    return false;
                }
            }

            this.highlight(line, col, undefined, end);
            return true;
        },

        focus_lemma_name(index, tries) {
            if (this.selectedIndex?.array_assign && !this.selectedIndex.equals?.([index, 'name']))
                this.selectedIndex.array_assign([index, 'name']);
            var input = this.$el?.querySelector(`input[name="lemma[${index}][name]"]`);
            if (!input) {
                if (tries < 180) {
                    this.$nextTick(() => {
                        requestAnimationFrame(() => this.apply_location_hash(tries + 1));
                    });
                    return true;
                }
                return false;
            }
            // Select after this turn's patches. A class update or a later
            // editor focus() would otherwise clear the range.
            this.$nextTick(() => {
                var el = this.$el?.querySelector(`input[name="lemma[${index}][name]"]`);
                if (!el) return;
                el.focus();
                el.setSelectionRange(0, el.value.length);
                (el.closest('div.lemma') || el).scrollIntoView({ block: 'center', inline: 'nearest' });
            });
            return true;
        },

        highlight(line, col, title, end) {
            var indices = this.line2indices(line);
            var line = indices.pop();
            if (line == null) {
                var [index, attr] = indices;
                switch (attr) {
                case 'proof':
                    var a = this.$el.querySelectorAll('a[data-hierarchy="caller"]')[index];
                    if (a) {
                        a.focus();
                        this.select_span(a.firstChild);
                    }
                    break;
                case 'given':
                    var span = this.$el.querySelector(`span.green[data-clipboard-text][index="${index}"]`);
                        this.select_span(span);
                    break;
                case 'imply':
                    var a = this.$el.querySelectorAll('a[data-hierarchy="callee"]')[index];
                        a.focus();
                        this.select_span(a.firstChild);
                    break;
                case 'name':
                    var input = this.$el.querySelector(`input[name="lemma[${index}][name]"]`);
                        input.focus();
                        input.select();
                    break;
                case 'attribute':
                    var input = this.$el.querySelector(`input[name="lemma[${index}][attribute]"]`);
                        this.select_span(input.nextElementSibling);
                    break;
                case 'comment':
                    var lemmaRoots = this.$el.querySelectorAll('div.lemma');
                    var commentEl = lemmaRoots[index] && lemmaRoots[index].querySelector('.lemma-comment');
                    if (commentEl) {
                        commentEl.focus();
                        this.select_span(commentEl);
                    }
                    break;
                case 'created':
                    var span = this.$el.querySelector(`a > span.date`);
                        this.select_span(span);
                    break;
                case 'updated':
                    var span = this.$el.querySelector(`p > span.date`);
                        this.select_span(span);
                    break;
                }
            }
            else if (!this.select(indices, line, col, title, end)) {
                var [index, attr] = indices;
                switch (attr) {
                case 'imply':
                        this.lemma[index].imply.insert = true;
                    this.$nextTick(() => {
                        this.select(indices, line, col, title, end);
                    });
                    break;
                case 'given':
                        this.lemma[index].given[indices[2]].insert = true;
                    this.$nextTick(() => {
                        this.select(indices, line, col, title, end);
                    });
                    break;
                }
            }
        },

        save() {
            var {save} = this.$parent;
            if (save)
                save();
            else
                form.submit();
        },

        new_file() {
            var {module} = this;
            if (module.match(/[.\/\\]$/))
                module = module.slice(0, -1);
            window.open(`?new=${module}`);
        },

        async fetch_prequisite(topology, use_axiom) {
            var {prequisite} = this;
            var {stdlib, sympy, linter, open, ...imports_dict} = prequisite;
            var requisites_stdlib = await this.process_inner_import_given_package(stdlib, topology, use_axiom);
            var requisites_sympy = await this.process_inner_import_given_package(sympy, topology, use_axiom);
            var stdlib_code = this.fetch_code_given_package(stdlib, requisites_stdlib);
            var sympy_code = this.fetch_code_given_package(sympy, requisites_sympy);
            var imports = [];
            for (var section in imports_dict)
                imports.push(...Object.keys(prequisite[section]).map(module => `import ${module}`));
            return [[...imports, ...Object.values(linter), ...this.fetch_open(open)].join('\n'), ...stdlib_code, ...sympy_code].join("\n\n");
        },

        fetch_code_given_package(pkg, requisites) {
            var codes = [];
            for (var module of topologicalSortDepthFirst(
                Object.fromEntries(
                    Object.entries(pkg).map(
                        ([module, code]) => [module, code.imports]
                    )
                )
            )) {
                var {code, axiom} = pkg[module];
                if (axiom && axiom.length) {
                    axiom = axiom.map(name => {
                        var index = requisites.findIndex(code => code.module == name);
                        if (index >= 0) {
                            var {declaration, lemma} = requisites[index];
                            return [...declaration, ...lemma].join("\n\n");
                        }
                    }).filter(code => code);
                    codes.push(...axiom);
                }
                codes.push(code);
            }
            return codes;
        },

        async process_inner_import_given_package(pkg, topology, use_axiom) {
            var requisites = [];
            for (var module in pkg) {
                var {axiom} = pkg[module];
                if (axiom && axiom.length)
                    await this.process_inner_import(topology, axiom, use_axiom, requisites, module);
            }
            return requisites;
        },

        async process_inner_import(topology, imports, axiom, requisites, parent) {
            var indicesToDelete = [];
            for (var imp of imports) {
                var index = topology.findIndex(code => code.module == imp);
                if (index >= 0) {
                    var codeObject = topology[index];
                    indicesToDelete.push(index);
                }
                else {
                    var sql = `
SELECT
    *
FROM
    axiom.lemma
where
    module = "${imp}"`;
                    var data = await form_post('request/execute', {sql, resultType: 1});
                    if (data.length) {
                        var codeObject = data[0];
                        codeObject.imports = JSON.parse(codeObject.imports);
                        codeObject.lemma = JSON.parse(codeObject.lemma);
                        codeObject.open = JSON.parse(codeObject.open);
                        codeObject.set_option = JSON.parse(codeObject.set_option);
                        codeObject.declaration = JSON.parse(codeObject.declaration);
                        await this.fetch_lemma(codeObject, axiom, parent);
                    }
                    else {
                        console.log(`module ${imp} not found`);
                        continue;
                    }
                }
                requisites.push(codeObject);
            }
            indicesToDelete.reverse();
            for (var index of indicesToDelete)
                topology.splice(index, 1);
        },

        fetch_open(open) {
            var {list, dict} = open;
            var keys = Object.keys(list);
            var open = [];
            keys = keys.join(' ');
            if (keys)
                open.push(`open ${keys}`);
            for (var key in dict) {
                var value = dict[key];
                value = Object.keys(value).join(' ');
                open.push(`open ${key} (${value})`)
            }
            return open;
        },

        async fetch_module_recursively(module, functions, parent) {
            var {prequisite} = this;
            var pkg = module.split('.')[0];
            if (prequisite[pkg][module])
                return;
            if (parent && parent.split('.')[0] == pkg)
                prequisite[pkg][parent].imports.push(module);
            prequisite[pkg][module] = { imports: [] };
            var {code} = await form_post('request/fetch', {module});
            var m;
            if (functions) {
                code = code.trim();
                var codes = [];
                for (var f of functions) {
                    var m = code.match(new RegExp(`(?<=\n)def ${f.replace(/\./g, '\\.')}\\b(?!\\.)[\\s\\S]*`));
                    if (m)
                        codes.push(m[0].split(/\n\n+/)[0]);
                }
                prequisite[pkg][module].code = codes.join("\n\n");
                return;
            }
            code = code.split("\n");
            var index = 0;
            for (var [i, line] of enumerate(code)) {
                if (m = line.match(/^import ([\w.]+)(.*)/)) {
                    var packages = m[1].split('.');
                    switch (packages[0]) {
                    case 'sympy':
                    case 'stdlib':
                        var match = m[2].trim().match(/^-- using((?: [\w.]+)+)/);
                        var functions = match? match[1].trim().split() : null;
                        console.log(`from ${module} import ${m[1]}`);
                        await this.fetch_module_recursively(m[1], functions, module);
                        if (!functions && pkg == packages[0]) 
                            prequisite[pkg][module].imports.push(m[1]);
                        break;
                    case 'Lemma':
                        if (!prequisite[pkg][module].axiom)
                            prequisite[pkg][module].axiom = [];
                        prequisite[pkg][module].axiom.push(packages.slice(1).join('.'));
                        break;
                    default:
                        setitem(prequisite, packages[0], m[1], true);
                        break;
                    }
                } 
                else if (m = line.match(/^open ([\w.' ]+)$/)) {
                    for (var name of m[1].trim().split(' '))
                        setitem(prequisite.open.list, name, true);
                }
                else if (m = line.match(/^open ([\w.']+) \(([\w.' ]+)\)$/)) {
                    var name = m[1];
                    for (var val of m[2].trim().split(' '))
                        setitem(prequisite.open.dict, name, val, true)
                }
                else if (line.length && !line.isspace()) {
                    index = i;
                    break;
                }
            }
            code = code.slice(index).join("\n");
            code = code.replace(/\/--.*?-\/\n*/sg, ''); // remove all docstrings
            prequisite[pkg][module].code = code.rtrim();
        },

        window_open(module) {
            if (this.seconds) {
                this.seconds += 10;
                this.seconds = Math.min(86400, this.seconds);
            }
            else
                this.seconds = 10;
            setTimeout(async seconds => {
                await sleep(seconds);
                window.open(
                    location.origin + location.pathname + `?lemma=${module}#window.close`,
                    '_blank'
                );
            }, 1000, this.seconds);
        },

        async fetch_lemma(codeObject, axiom, parent) {
            var {module, imports, lemma, open} = codeObject;
            // console.log(`fetching ${module}`);
            var {prequisite} = this;
            if (module.match(/__/))
                prequisite.linter['linter.style.nameCheck'] = 'set_option linter.style.nameCheck false';
            else if (module.match(/(?<=\.|^)([\w'!₀-₉]+)\.\1(?=\.|$)/))
                prequisite.linter['linter.dupNamespace'] = 'set_option linter.dupNamespace false';
            if (!lemma.length)
                this.window_open(module);
            var hit = false;
            for (var [i, lemma] of enumerate(lemma)) {
                var {name} = lemma;
                lemma.name = module;
                if (name != 'main')
                    lemma.name += '.' + name.toLowerCase();
                var lemmaType;
                if (module == this.module && name == 'main')
                    lemmaType = 'theorem';
                else if (axiom) {
                    delete lemma.proof;
                    delete lemma.comment;
                    var m = lemma.imply.lean.match(/(.+) ?:=( ?by| ?calc|$)/);
                    if (m)
                        lemma.imply.lean = m[1];
                    lemmaType = 'axiom';
                }
                else {
                    lemmaType = 'lemma';
                    hit ||= !lemma.comment;
                }
                if (lemma.attribute) {
                    // lemma.attribute.remove('main');
                    lemma.attribute.clear();
                }
                delete lemma.accessibility;
                lemma = fetch_lemma(lemma, lemmaType, false);
                codeObject.lemma[i] = lemma;
                if (lemma.match(/\bmain\]/)) {
                    console.log(lemma);
                    this.window_open(module);
                }
            }

            if (hit && false)
                // console.log(module, 'has no comment');
                this.window_open(module);
            var submodules = [];
            for (let module of imports) {
                var section = module.split('.');
                switch (section[0]) {
                case 'Lemma':
                    module = section.slice(1).join('.');
                    submodules.push(module);
                    break;
                case 'sympy':
                case 'stdlib':
                    if (section[1] == 'Basic')
                        break;
                    console.log(`from ${codeObject.module} import ${module}`);
                    await this.fetch_module_recursively(module, null, parent);
                    break;
                default:
                    setitem(prequisite, section[0], module, true);
                    break;
                }
            }
            codeObject.imports = submodules;
            for (var name of open) {
                if (name.isArray) {
                    for (var name of name)
                        setitem(prequisite.open.list, name, true);
                }
                else {
                    [[key, values]] = Object.entries(name);
                    for (var val of values)
                        setitem(prequisite.open.dict, key, val, true)
                }
            }
        },

        async fetch_lemma_sequentially(topology, axiom) {
            for (var codeObject of topology) {
                try {
                    await this.fetch_lemma(codeObject, axiom);
                }
                catch (err) {
                    var {module} = codeObject;
                    alert(`error fetching ${module}`);
                    this.window_open(module);
                }
            }
        },

        fetch_dependency(topology) {
            var declaration = [];
            var lemma = [];
            for (var codeObject of topology) {
                declaration.push(...codeObject.declaration);
                lemma.push(...codeObject.lemma);
            }
            return [...declaration, ...lemma];
        },

        update(indices, value) {
            if (!value)
                return;
            if (value.isArray) {
                for (var i of range(value.length))
                    this.update([...indices, i], value[i]);
            }
            else if (typeof value == 'object') {
                if (value._) {
                    var {editor} = value;
                    if (editor) {
                        var value = editor.getValue();
                        if (value?.isString) {
                            var oldValue = getitem(this.lemma, ...indices);
                            if (oldValue?.isString)
                                setitem(this.lemma, ...indices, value);
                            else if (oldValue?.lean.isString)
                                setitem(this.lemma, ...indices, 'lean', value);
                        }
                    }
                    return;
                }
                for (var [key, value] of Object.entries(value)) {
                    this.update([...indices, key], value);
                }
            }
        },

		keydown(event) {
			switch (event.key) {
			case 'F5':
				event.preventDefault();
				this.echo(this.module);
				break;
			}
		},

		beginEchoWait() {
			document.documentElement.classList.add('lemma-echo-wait');
			if (this._echoKeyBlock) return;
			this._echoKeyBlock = (event) => {
				event.preventDefault();
				event.stopPropagation();
			};
			window.addEventListener('keydown', this._echoKeyBlock, true);
			window.addEventListener('keypress', this._echoKeyBlock, true);
			window.addEventListener('keyup', this._echoKeyBlock, true);
		},

		endEchoWait() {
			document.documentElement.classList.remove('lemma-echo-wait');
			if (!this._echoKeyBlock) return;
			window.removeEventListener('keydown', this._echoKeyBlock, true);
			window.removeEventListener('keypress', this._echoKeyBlock, true);
			window.removeEventListener('keyup', this._echoKeyBlock, true);
			this._echoKeyBlock = null;
		},

        select_span(span) {
            if (!span)
                return;
            var range = document.createRange();
            range.selectNodeContents(span);
            var selection = window.getSelection();
            selection.removeAllRanges();
            selection.addRange(range);
        },

        focus(cmObj, line, start, stop, title) {
            if (!cmObj.editor) {
                console.log('editor not ready, retrying in 100ms...');
                return sleep(0.1).then(() => this.focus(cmObj, line, start, stop, title));
            }
            let cm = cmObj.editor;
            if (title) {
                // Mark the text range and apply styling/title
                var tilde = '~'.repeat(stop - start);
                const mark = cm.markText(
                    { line, ch: start },
                    { line, ch: stop },
                    {
                        className: 'erroneous-text', // CSS class for styling
                        tilde,
                        title,                       // Tooltip text
                        attributes: { title, tilde } // Alternative for some setups
                    }
                );
                // cm.removeLineClass(line, "gutter", "panic");
                cm.addLineClass(line, "gutter", "panic");
            }
            else {
                // replace selection with the span and scroll it into view (#anchor / jump)
                if (cm.setSelection)
                    cm.setSelection({ line, ch: start }, { line, ch: stop });
                else {
                    cm.setCursor(line, start);
                    cm.addSelection({ line, ch : start}, { line, ch: stop });
                }
            }
            // #lemmaName already selected that name. A later error mark must
            // not move the caret onto another editor.
            var nameHash = false;
            if (location.hash) {
                var h = decodeURIComponent(location.hash.slice(1));
                nameHash = h && h !== 'window.close' && !/^\d/.test(h) && !h.includes(':');
            }
            if (nameHash)
                return;
            cm.focus();
            try {
                cm.getWrapperElement()?.scrollIntoView({ block: "center", inline: "nearest" });
            } catch (e) {}
        },

        openContainingFolder() {
            var search = location.search;
            var index = search.lastIndexOf('.');
            if (index < 0)
                index = search.lastIndexOf('/');
            ++index;
            // `search` will end with [./] to ensure it is a folder
            var hash = search.substring(index);
            if (hash)
                location.hash = hash;
            location.search = search.substring(0, index);
        },

        /**
         * Focus and select the first line of the formula a search result matched.
         * `given`/`imply` switch to editor mode first, so the CodeMirror leaf is
         * created on the next tick; `focus()` retries while its editor is async.
         */
        focus_formula(index, section, latexId) {
            var lemma = this.lemma && this.lemma[index];
            if (!lemma)
                return false;
            var indices, lean;
            switch (section) {
            case "given": {
                var given = lemma.given && lemma.given[latexId];
                if (!given)
                    return false;
                given.insert = true;
                indices = [index, "given", latexId];
                lean = given.lean;
                break;
            }
            case "imply": {
                if (!lemma.imply)
                    return false;
                lemma.imply.insert = true;
                indices = [index, "imply"];
                lean = lemma.imply.lean;
                break;
            }
            case "proof": {
                var proof = lemma.proof;
                if (!proof)
                    return false;
                indices = [index, "proof"];
                var by = proof.by ? "by" : (proof.calc ? "calc" : null);
                if (by) {
                    indices.push(by);
                    proof = proof[by];
                }
                var step = proof && proof[latexId];
                if (!step)
                    return false;
                indices.push(latexId);
                lean = step.lean;
                break;
            }
            default:
                return false;
            }
            var len = (String(lean ?? "").split("\n")[0] ?? "").length;
            var tries = 0;
            var attempt = () => {
                var cm = getitem(this.renderLean, ...indices);
                if (cm) {
                    this.focus(cm, 0, 0, len);
                    return;
                }
                if (tries++ < 180)
                    requestAnimationFrame(attempt);
            };
            this.$nextTick(attempt);
            return true;
        },

        select(indices, line, col, title, end) {
            var item = getitem(this.lemma, ...indices);
            if (!item || item.lean == null)
                return false;
            var text = item.lean.split('\n')[line];
            var cm = getitem(this.renderLean, ...indices);
            if (cm) {
                if (end != null && end !== undefined) {
                    // #anchor: select the matched identifier span exactly
                    this.focus(cm, line, col, end, title);
                } else if (col != null && col !== '' && !Number.isNaN(+col)) {
                    // determine the end of the code segment
                    form_post('request/segment_detection', {lean: text.slice(col)}).then(data => {
                        var {lean} = data;
                        var m = lean.match(/(.*?) *-- .*/);
                        if (m)
                            lean = m[1];
                        this.focus(cm, line, col, col + lean.length, title);
                    });
                }
                else
                    this.focus(cm, line, text.match(/^\s*/)[0].length, text.length, title);
                return true;
            }
        },

        line2indices(find) {
            find -= 1;
            var line = this.initial_line;
            var {declaration} = this;
            if (declaration) {
                for (let index of range(declaration.length)) {
                    line += 2;
                    // declaration, e.g. `def f (x : α) := …`
                    var line_def = line;
                    line += declaration[index].split("\n").length;
                    if (find < line)
                        return ['declaration', index, find - line_def];
                }
            }


            for (let index of range(this.lemma.length)) {
                line += 2;
                var lemma = this.lemma[index];
                if (lemma.comment) {
                    line += lemma.commentLines ?? 1;
                    if (find < line)
                        return [index, 'comment', null];
                }
                if (lemma.attribute) {
                    ++line; // @[main]
                    if (find < line)
                        return [index, 'attribute', null];
                }
                ++line; // private lemma main
                if (find < line)
                    return [index, 'name', null];
                var {instImplicit, strictImplicit, implicit, explicit, given, default: Default} = lemma;
                if (instImplicit) {
                    // instImplicit: [Field α]
                    var line_instImplicit = line;
                    line += instImplicit.split("\n").length;
                    if (find < line)
                        return [index, 'instImplicit', find - line_instImplicit];
                }

                if (strictImplicit) {
                    // strictImplicit: ⦃x : α⦄
                    var line_strictImplicit = line;
                    line += strictImplicit.split("\n").length;
                    if (find < line)
                        return [index, 'strictImplicit', find - line_strictImplicit];
                }
                    
                if (implicit) {
                    // implicit: {x : α}
                    var line_implicit = line;
                    line += implicit.split("\n").length;
                    if (find < line)
                        return [index, 'implicit', find - line_implicit];
                }
                if (given || explicit || Default) {
                    ++line; // --given
                    if (find < line)
                        return [index, 'given', null];
                    if (explicit) {
                        // explicit: (left : Bool)
                        var line_explicit = line;
                        line += explicit.split("\n").length;
                        if (find < line)
                            return [index, 'explicit', find - line_explicit];
                    }
                    if (given) {
                        // given: (h : a = b)
                        for (var i of range(given.length)) {
                            var line_given = line; 
                            line += given[i].lean.split("\n").length;
                            if (find < line)
                                return [index, 'given', i, find - line_given];
                        }
                    }
                    if (Default) {
                        // default: (left : Bool := false)
                        var line_default = line;
                        line += Default.split("\n").length;
                        if (find < line)
                            return [index, 'default', find - line_default];
                    }
                }
                ++line; // -- imply
                if (find < line)
                    return [index, 'imply', null];
                
                var line_imply = line;
                line += lemma.imply.lean.split("\n").length;
                if (find < line)
                    return [index, 'imply', find - line_imply];

                ++line; // -- proof
                if (find < line)
                    return [index, 'proof', null];
                
                var {proof} = this.lemma[index];
                if (!proof)
                    continue;
                var attr = proof.by? 'by' : (proof.calc? 'calc' : null);
                proof = proof.by?? proof.calc?? proof;
                if (!proof)
                    continue;
                for (var i of range(proof.length)) {
                    var line_start = line;
                    var {lean, latex} = proof[i]
                    if (!lean) continue;
                    // if (!lean && latex) continue;
                    line += lean.split("\n").length;
                    // at this point, `line` is exact the line number of the `lean` code 
                    if (find < line) {
                        var offset = find - line_start;
                        if (attr)
                            return [index, 'proof', attr, i, offset];
                        else
                            return [index, 'proof', i, offset];
                    }
                }
            }

            line += 2;
            return ['date', find < line? 'created' : 'updated', null];
        },

        indices2line(indices) {
            var line = this.initial_line + 1;
            var [i, attr] = indices;
            const By = typeof indices[2] == 'string' ? indices[2] : null;
            const Index = By ? indices[3] : indices[2];
            var offset = By ? indices[4] : indices[3];
            if (offset)
                line += offset;
            for (let index of range(i + 1)) {
                line += 2;
                var lemma = this.lemma[index];
                if (lemma.comment) {
                    if (index == i && attr == 'comment')
                        return line;
                    line += lemma.commentLines ?? 1;
                }

                if (lemma.attribute) {
                    if (index == i && attr == 'attribute')
                        return line;
                    ++line; // @[main]
                }

                if (index == i && attr == 'name')
                    return line;
                ++line; // private lemma main
                var {instImplicit, strictImplicit, implicit, explicit, given, default : Default} = lemma;
                if (instImplicit) {
                    if (index == i && attr == 'instImplicit')
                        return line;
                    // instImplicit: [Field α]
                    line += instImplicit.split("\n").length;
                }

                if (strictImplicit) {
                    if (index == i && attr == 'strictImplicit')
                        return line;
                    // strictImplicit: ⦃x : α⦄
                    line += strictImplicit.split("\n").length;
                }
                    
                if (implicit) {
                    if (index == i && attr == 'implicit')
                        return line;
                    // implicit: {x : α}
                    line += implicit.split("\n").length;
                }
                if (given || explicit || Default) {
                    if (index == i && attr == 'given' && indices[2] == null)
                        return line;
                    ++line; // --given
                    if (explicit) {
                        // explicit: (left : Bool)
                        line += explicit.split("\n").length;
                        if (index == i && attr == 'explicit')
                            return line;
                    }
                    if (given) {
                        // given: (h : a = b)
                        for (var j of range(given.length)) {
                            if (index == i && attr == 'given' && j == indices[2])
                                return line;
                            line += given[j].lean.split("\n").length;
                        }
                    }
                    if (Default) {
                        // default: (left : Bool := false)
                        line += Default.split("\n").length;
                        if (index == i && attr == 'default')
                            return line;
                    }
                }

                if (index == i && attr == 'imply' && indices.length == 3 && indices[2] == null)
                    return line;
                ++line; // -- imply

                if (index == i && attr == 'imply')
                    return line;
                line += lemma.imply.lean.split("\n").length;
                if (index == i && attr == 'proof' && indices[2] == null)
                    return line;
                ++line; // -- proof
                var {proof} = this.lemma[index];
                if (!proof)
                    continue;
                // var by = proof.by? 'by' : (proof.calc? 'calc' : null);
                proof = proof.by?? proof.calc?? proof;
                if (!proof)
                    continue;
                for (var j of range(proof.length)) {
                    if (index == i && j == Index)
                        return line;
                    var {lean} = proof[j];
                    if (lean)
                        line += lean.split("\n").length;
                }
            }

            if (indices[0] == this.lemma.length)
                line += 2;
            return line + 1;
        },

        *regexp2indices(regexp, match_comment, whole_word=true) {
            if (whole_word) {
                regexp = `\\b${regexp}\\b`;
                regexp = new RegExp(regexp);
            }
            for (let index of range(this.lemma.length)) {
                var lemma = this.lemma[index];

                var {instImplicit, strictImplicit, implicit, explicit, given, default: Default} = lemma;
                if (instImplicit) {
                    // instImplicit: [Field α]
                    for (var [offset, line] of enumerate(instImplicit.split("\n"))) {
                        if (line.match(regexp))
                            yield [index, 'instImplicit', offset];
                    }
                }

                if (strictImplicit) {
                    // strictImplicit: ⦃x : α⦄
                    for (var [offset, line] of enumerate(strictImplicit.split("\n"))) {
                        if (line.match(regexp))
                            yield [index, 'strictImplicit', offset];
                    }
                }
                    
                if (implicit) {
                    // implicit: {x : α}
                    for (var [offset, line] of enumerate(implicit.split("\n"))) {
                        if (line.match(regexp))
                            yield [index, 'implicit', offset];
                    }
                }
                if (explicit) {
                    // explicit: (left : Bool)
                    for (var [offset, line] of enumerate(explicit.split("\n"))) {
                        if (line.match(regexp))
                            yield [index, 'explicit', offset];
                    }
                }
                if (given) {
                    // given: (h : a = b)
                    for (var i of range(given.length)) {
                        for (var [offset, line] of enumerate(given[i].lean.split("\n"))) {
                            if (line.match(regexp))
                                yield [index, 'given', i, offset];
                        }
                    }
                }
                if (Default) {
                    // default: (left : Bool := false)
                    for (var [offset, line] of enumerate(explicit.split("\n"))) {
                        if (line.match(regexp))
                            yield [index, 'default', offset];
                    }
                }
                for (var [offset, line] of enumerate(lemma.imply.lean.split("\n"))) {
                    if (line.match(regexp))
                        yield [index, 'imply', offset];
                }
                var {proof} = this.lemma[index];
                if (!proof)
                    continue;
                var attr = proof.by? 'by' : (proof.calc? 'calc' : null);
                proof = proof.by?? proof.calc?? proof;
                if (!proof)
                    continue;
                for (var i of range(proof.length)) {
                    for (var [offset, line] of enumerate(proof[i].lean.split("\n"))) {
                        if (line.match(regexp))
                            if (attr)
                                yield [index, 'proof', attr, i, offset];
                            else
                                yield [index, 'proof', i, offset];
                    }
                }
            }

            for (let index of range(this.lemma.length)) {
                var lemma = this.lemma[index];
                if (lemma.comment && match_comment) {
                    for (var [offset, line] of enumerate(lemma.comment.split("\n"))) {
                        if (line.match(regexp))
                            yield [index, 'comment', offset];
                    }
                }
            }
        },

        click_left: clickLeftDocument,

        delete(indices) {
            var [index, attr] = indices;
            switch (attr) {
            case 'instImplicit':
                this.lemma[index].instImplicit = null;
                break;
            case 'strictImplicit':
                this.lemma[index].strictImplicit = null;
                break;
            case 'implicit':
                this.lemma[index].implicit = null;
                break;
            case 'given':
                var j = indices[2];
                this.lemma[index].given.delete(j);
                break;
            case 'explicit':
                this.lemma[index].explicit = null;
                break;
            case 'imply':
                this.lemma[index].imply = null;
                break;
            case 'proof':
                var proof = this.lemma[index].proof;
                if (indices.length == 4) {
                    proof = proof[indices[2]];
                    var i = indices[3];
                }
                else {
                    var i = indices[2];
                }
                proof.delete(i);
                break;
            }
        },

        set_proof_open(index, open) {
            var next = [...this.proofOpen];
            next[index] = open;
            this.proofOpen = next;
        },

        demand_proof(index) {
            if (!this.proofOpen[index])
                this.set_proof_open(index, true);
            if (!this._proofFetched)
                this.fetch_proof(this.module).catch(err => console.error('[fetch_proof]', err));
        },

        toggle_proof(index) {
            var open = !this.proofOpen[index];
            this.set_proof_open(index, open);
            if (open && !this._proofFetched)
                this.fetch_proof(this.module).catch(err => console.error('[fetch_proof]', err));
        },

        fetch_proof(module) {
            if (this._proofFetched)
                return Promise.resolve();
            if (!this.lemma.any(lemma => !lemma.proof)) {
                this._proofFetched = true;
                return Promise.resolve();
            }
            if (!this._proofPromise) {
                this._proofPromise = this.load_proof(module).finally(() => {
                    this._proofPromise = null;
                });
            }
            return this._proofPromise;
        },

        async load_proof(module) {
            var proofs = await form_post('request/proof', { module });
            this._proofFetched = true;
            var filled = false;
            if (proofs?.length) {
                // Given and imply have painted. Fill proof on the next frame.
                await new Promise((resolve) => requestAnimationFrame(resolve));
                for (var [i, proof] of enumerate(proofs)) {
                    if (proof && this.lemma[i]) {
                        this.lemma[i].proof = proof;
                        filled = true;
                    }
                }
                this.refresh = true;
            }
            // Echo only when this module has no stored proof LaTeX at all.
            // `omega`, `let`/`set`, and a trailing `main …` step stay null after
            // Echo; one such step must not recompile a row MySQL already holds.
            // A lightweight refresh can store `proof: null` and leave this POST
            // with lean text only; that case still goes through Echo.
            var stored = this.lemma.some(lemma => this.proofHasStoredLatex(lemma));
            if ((!filled || (!stored && this.lemma.any(lemma => this.heed_update(lemma)))) && !getParameterByName('new'))
                this.echo(module).catch(err => console.error('[echo]', err));
            if (!proofs?.length)
                return;
            this.$nextTick(() => {
                requestAnimationFrame(() => {
                    if (location.hash)
                        this.apply_location_hash();
                    this.highlight_sorry_errors();
                });
            });
        },

        highlight_sorry_errors() {
            var sorry = this._sorryErrors;
            if (!sorry || !sorry.length)
                return;
            if (this.lemma.any(lemma => !lemma.proof))
                return;
            this._sorryErrors = null;
            var sorryRegexp = /(?<!^ *--.*)\bsorry\b/;
            var [...indices] = this.regexp2indices(sorryRegexp, false, false);
            for (var [err, index] of zip(sorry, indices)) {
                var line = this.indices2line(index);
                var offset = index.pop();
                var code = getitem(this.lemma, ...index);
                var col = err.col;
                var m = code?.lean?.split('\n')[offset]?.match(sorryRegexp);
                if (m)
                    col = m.index;
                this.highlight(line, col, err.info);
                err.line = line;
                err.col = col;
            }
        },

        focus_main_proof() {
            var i = this.lemma.findIndex(lemma => lemma.name == 'main');
            if (i < 0)
                i = 0;
            var lemmaEl = this.$el?.querySelectorAll?.('div.lemma')?.[i];
            var proofLean = getitem(this.renderLean, i, 'proof');
            var editor = null;
            if (proofLean) {
                var attr = proofLean.by ? 'by' : (proofLean.calc ? 'calc' : null);
                var step = attr ? proofLean[attr][0] : proofLean[0];
                var cm = step?.editor;
                if (!cm)
                    return false;
                cm.setCursor(0, 0);
                editor = cm.getWrapperElement?.() || lemmaEl?.querySelector('.cm-editor') || null;
                var content = editor?.querySelector('.cm-content');
                if (content && typeof content.focus === 'function')
                    content.focus({ preventScroll: true });
                else
                    cm.focus();
            }
            else {
                if (!lemmaEl)
                    return false;
                var activeEditor = document.activeElement?.closest?.('.cm-editor');
                if (activeEditor && lemmaEl.contains(activeEditor)) {
                    editor = activeEditor;
                }
                else {
                    var editors = lemmaEl.querySelectorAll('.cm-editor');
                    editor = editors.length ? editors[editors.length - 1] : null;
                    if (!editor)
                        return false;
                    var content = editor.querySelector('.cm-content');
                    if (content && typeof content.focus === 'function')
                        content.focus({ preventScroll: true });
                }
            }
            if (!editor)
                editor = lemmaEl?.querySelector('button.transparent') || lemmaEl;
            if (!editor)
                return false;
            // Focus first (without scrolling), then bring the focused editor into view.
            var scrollIntoView = () => {
                if (editor.isConnected)
                    editor.scrollIntoView({ block: 'center', inline: 'nearest' });
            };
            scrollIntoView();
            // Re-center after the next layout frame in case fonts/editors finish laying out.
            requestAnimationFrame(() => {
                if (document.activeElement && editor.contains(document.activeElement))
                    scrollIntoView();
            });
            return true;
        },

        focus_main_proof_when_ready(tries = 0) {
            this.$nextTick(() => {
                if (this.focus_main_proof())
                    return;
                if (tries < 180)
                    requestAnimationFrame(() => this.focus_main_proof_when_ready(tries + 1));
            });
        },

        async echo(module){
            if (this._echoing) return;
            this._echoing = true;
            this.beginEchoWait();
            try {
                var code = await form_post('request/echo', {module});
                var {lemma, meta} = code;
                if (!meta || typeof meta !== 'object' || Array.isArray(meta))
                    meta = {error: []};
                if (!Array.isArray(meta.error))
                    meta.error = [];
                this.lemma.array_assign(lemma);
                this.meta.error.array_assign(meta.error);
                this.refresh = true;
                // Remount wipes CM selection; re-apply #anchor after new leaves exist.
                if (location.hash) {
                    this.$nextTick(() => {
                        requestAnimationFrame(() => this.apply_location_hash());
                    });
                }
            } finally {
                this._echoing = false;
                this.endEchoWait();
            }
        },
    },
    
	directives: {
		finish: {
			mounted(el, binding) {
			},
		},
	},
});

const { action, href_switch, click_left, keydown } = self.globals;
//http://docs.mathjax.org/en/latest/web/typeset.html#typeset-clear
//http://docs.mathjax.org/en/latest/advanced/typeset.html
//http://docs.mathjax.org/en/latest/web/typeset.html#typeset-async
//http://docs.mathjax.org/en/latest/web/typeset.html#get-math-items
</script>

<style scoped>
.lemma-page:has(.hierarchy-link > a[data-hierarchy="caller"] + .hierarchy-list) {
    /* Keep the last proof scrollable only while its callees are visible. */
    padding-bottom: min(344px, 50vh);
}
.warning {
  color: #B5A642;
}

.error {
  color: red;
}

.error:hover {
  cursor: pointer;
}

[v-cloak] {
  display: none !important;
}

.bottom-line {
  width: auto;
  height: 50px;
  position: relative;
}

.bottom-line p.right {
  position: absolute;
  bottom: 0;
  right: 0;
}

.bottom-line p.left {
  position: absolute;
  bottom: 0;
  left: 0;
}

.pre-wrap {
  white-space: pre-wrap;
}

span.date {
  font-size: 12px;
}

div.lemma + div.lemma {
    /* add spaces between two consecutive tags of div.lemma */
    margin-top: 2em;
}

button.transparent {
	background-color: inherit;
	border-style: none;
	outline: none;
    font-size: 1.1em;
}

button.transparent:hover{
	background-color: red;
}

</style>
<style>

html.lemma-echo-wait,
html.lemma-echo-wait * {
  cursor: wait !important;
}

.erroneous-text {
  position: relative;
  display: inline-block;
}

.erroneous-text::after {
  content: attr(tilde);
  position: absolute;
  bottom: -9px; /* Adjust vertical position */
  left: 0;
  width: 100%; /* Match parent width */
  white-space: nowrap; /* Keep tildes in single line */
  overflow: hidden; /* Hide excess tildes */
  letter-spacing: 1px; /* Adjust spacing between tildes */
  color: red;
}

.panic {
  position: relative;
}

.panic:before{
	width: 4px;
	height: 1.5px;
	position: absolute;
	left: 0px;
	top: 11.5px;
	content: "";
	transform: rotate(-45deg);
	background: red;
	box-shadow: 1px 1px 0 0 #9da0a0;
	z-index: 0;
}
    
.panic:after {
	width: 6px;
	height: 6px;
	position: absolute;
	left: 2.3px;
	top: 6px;
	content: "";
	background: red;
	border-radius: 50%;
	box-shadow: 1px 1px 0 0 #9da0a0;
	z-index: 0;
}

</style>
