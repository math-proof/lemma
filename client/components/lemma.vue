<template>
    <div class=lemma>
        <template v-if=wrapper>
            <textarea class="green lemma-wrapper" :name="`lemma[${index}][wrapper]`" :value=wrapper :rows=wrapper_rows :cols=wrapper_cols @keydown=keydown_textarea @input=inputWrapper></textarea>
        </template>
        <template v-if=comment>
            <span class=green>/--</span><br>
            <div class=lemma-comment :class=class_comment tabindex=1000 @keydown=keydown_comment @click.left.stop=click_select_comment>
                <template v-if="markdownComment && !commentEditMode">
                    <!-- Docstring HTML from MarkdownParser (tables etc.). Avoid the Vue AST component
                         tree here: leftover MarkdownCaret + async SFCs left /-- ... -/ blank. -->
                    <div class="green lemma-comment-markdown" :key="'cmd-' + commentTypesetKey" v-latex v-clipboard :data-clipboard-text=comment v-html="markdownComment.html"></div>
                    <input type=hidden :name="`lemma[${index}][comment]`" :value=comment />
                </template>
                <textarea v-else :ref="$refs.commentTextarea" class=green :name="`lemma[${index}][comment]`" :value=comment :rows=comment_rows :cols=comment_cols @keydown=keydown_textarea @input=inputComment></textarea>
            </div>
            <span class=green>-/</span>
            <br>
        </template>
        <template v-if=attribute>
            <input type=hidden :name="`lemma[${index}][attribute]`" :value=JSON.stringify(attribute) />
            <span class=lemma-attribute-area @keydown=maybeDeleteAttributeToken>
                <span class=orange>@[</span><template v-for="(part, i) in attribute" :key="`attr-${index}-${i}`"><span v-if="i > 0" class=orange>, </span><span class="blue lemma-attr-part" :data-attr-index=i tabindex=0>{{ part }}</span></template><span class=orange>]</span>
            </span><br>
        </template>

        <select v-if=accessibility :name="`lemma[${index}][accessibility]`" :value=accessibility :style=style_select(accessibility)>
            <option v-for="value of accessibilities" :value=value>{{value}}</option>
        </select>

        <span v-clipboard class=blue :data-clipboard-text=leanSourceCode>lemma</span> <input class=orange :class=class_name :name="`lemma[${index}][name]`" :value=name :size="name.length + 1" @keydown=keydown_input :title=leanSourceCode />
        {{ instImplicit || strictImplicit || implicit || given || explicit? '': ':'}}
        <renderLean v-if=instImplicit :text="given || explicit || strictImplicit || implicit? instImplicit: instImplicit + ' :'" :index="[index, 'instImplicit']"></renderLean>
        <renderLean v-if=strictImplicit :text="given || explicit || implicit? strictImplicit: strictImplicit + ' :'" :index="[index, 'strictImplicit']"></renderLean>
        <renderLean v-if=implicit :text="given || explicit? implicit: implicit + ' :'" :index="[index, 'implicit']"></renderLean>
        <div v-if="explicit || given || self.default">
            <hr>
            <span v-clipboard class=green :data-clipboard-text=lemmaName :index=index><b>-- given</b></span>
            <renderLean v-if=explicit :text=explicit :index="[index, 'explicit']"></renderLean>
            <div v-if=given v-for="given, i of given" @keydown=keydown_div @click.left.stop=click_select :index=i :class="class_given(i)" tabindex="1000">
                <renderLean v-if=given.insert :text=given.lean :index="[index, 'given', i]"></renderLean>
                <template v-else>
                    <div class="latex-hover" @mouseenter="demandFingerprint('given', i)">
                        <p v-latex.block=given.latex></p>
                        <a v-if="fingerprintOf('given', i)" v-clipboard :data-clipboard-text="fingerprintOf('given', i)" class="fingerprint" :href="fingerprintHref('given', i)" @click.stop>{{ fingerprintOf('given', i) }}</a>
                    </div>
                    <input type=hidden :name="`lemma[${index}][given][${i}]`" :value=given.lean />
                </template>
            </div>
            <renderLean v-if=default :text=default :index="[index, 'default']"></renderLean>
        </div>
        <hr>
        <HierarchyLink :key="module" :module="module" direction="callee" :fallback="`?mathlib=${name}`">
            <span v-clipboard class=green :data-clipboard-text=lemmaName><b>-- imply</b></span>
        </HierarchyLink>
        <div @keydown=keydown_div @click.left.stop=click_select :class=class_imply tabindex="1000">
            <renderLean v-if=imply.insert :text=imply.lean :index="[index, 'imply']"></renderLean>
            <template v-else>
                <p v-if="implyDefsLatex()" v-latex.block="implyDefsLatex()" class="imply-defs"></p>
                <div class="latex-hover" @mouseenter="demandFingerprint('imply', 0)">
                    <p v-latex.block="implyConclusionLatex()" class="imply-conclusion"></p>
                    <a v-if="fingerprintOf('imply', 0)" v-clipboard :data-clipboard-text="fingerprintOf('imply', 0)" class="fingerprint" :href="fingerprintHref('imply', 0)" @click.stop>{{ fingerprintOf('imply', 0) }}</a>
                </div>
                <input type=hidden :name="`lemma[${index}][imply]`" :value=imply.lean />
            </template>
        </div>
        <template v-if=proof_available>
            <hr>
            <HierarchyLink :key="'caller:' + module" :module="module" direction="caller">
                <span class=green><b>-- proof</b></span>
            </HierarchyLink>
            <button type=button class=transparent @click=click_proof :title=proof_button_title>{{proof_button_text}}</button>
            <template v-if="proof_show && proof">
                <div v-for="(code, i) in get_proof_list(proof)" :key="`${refresh}-${index}-proof-${i}`" class="proof-step">
                    <renderLean :text=code.lean :index="get_index(index, i)"></renderLean>
                    <div v-if="proofLatex(code)" class="latex-hover" @mouseenter="demandFingerprint('proof', i)">
                        <p v-latex.block="proofLatex(code)"></p>
                        <a v-if="fingerprintOf('proof', i)" v-clipboard :data-clipboard-text="fingerprintOf('proof', i)" class="fingerprint" :href="fingerprintHref('proof', i)" @click.stop>{{ fingerprintOf('proof', i) }}</a>
                    </div>
                </div>
            </template>
        </template>
    </div>
</template>

<script setup>
import Vue from "../js/vue.js";
import HierarchyLink from "./HierarchyLink.vue";
import { form_post } from "../js/http.js";
import { clipboard } from "../js/clipboard.js";
import { renderMathInElement } from "../js/katex.js";
import renderLean from "./renderLean.vue";
import MarkdownParser from "../parser/markdown.js";

console.log('import lemma.vue');

const props = defineProps(['comment', 'attribute', 'accessibility', 'name', 'instImplicit', 'strictImplicit', 'implicit', 'explicit', 'given', 'default', 'imply', 'proof', 'proofOpen', 'index', 'wrapper']);

function splitTopLevelAlignRows(body) {
    const rows = [];
    let start = 0;
    let braces = 0;
    let env = 0;
    for (let i = 0; i < body.length; i++) {
        const ch = body[i];
        if (ch === '\\') {
            if (body.startsWith('\\begin{', i)) {
                env++;
                i += 6;
                continue;
            }
            if (body.startsWith('\\end{', i)) {
                env = Math.max(0, env - 1);
                i += 4;
                continue;
            }
            if (body[i + 1] === '\\' && braces === 0 && env === 0) {
                rows.push(body.slice(start, i));
                i++;
                if (body[i + 1] === '\n') i++;
                start = i + 1;
                continue;
            }
            i++;
            continue;
        }
        if (ch === '{') braces++;
        else if (ch === '}') braces = Math.max(0, braces - 1);
    }
    rows.push(body.slice(start));
    return rows;
}

/** Split leading let/have definition rows from the final imply conclusion. */
function splitImplyLatex(latex) {
    const text = latex || '';
    const match = /^\\begin\{align\*\}\n([\s\S]*)\n\\end\{align\*\}([\s\S]*)$/.exec(text);
    if (!match)
        return { defs: '', conclusion: text };
    const rows = splitTopLevelAlignRows(match[1]);
    const defRow = /^&\s*\{\\color\{#00f\}(?:let|have|set|replace)I?\}/;
    let split = 0;
    while (split < rows.length && defRow.test(rows[split].trimStart()))
        split++;
    if (split === 0 || split === rows.length)
        return { defs: '', conclusion: text };
    const wrap = (list) => '\\begin{align*}\n' + list.join('\\\\\n') + '\n\\end{align*}';
    return {
        defs: wrap(rows.slice(0, split)),
        conclusion: wrap(rows.slice(split)) + match[2],
    };
}

const self = new Vue({
  props,

  $refs: {
    commentTextarea: null,
  },

  data() {
      return {
          postname: 'lemma',
          markdownComment: null,
          commentEditMode: false,
          commentTypesetKey: 0,
          accessibilities: ['public', 'protected', 'private', 'public nonrec', 'protected nonrec', 'private nonrec', 'noncomputable', 'private noncomputable', 'scoped', 'nonrec'],
          fingerprintText: {},
      };
  },

  computed: {
    comment_rows() {
      var {comment} = this;
      return comment.split('\n').length;
    },

    comment_cols() {
            var {comment} = this;
			return max(comment.split('\n').map(arg => max(arg.length, 200)));
    },

    wrapper_rows() {
        var {wrapper} = this;
        return wrapper ? wrapper.split('\n').length : 1;
    },

    wrapper_cols() {
        var {wrapper} = this;
        return wrapper ? max(wrapper.split('\n').map(arg => max(arg.length, 200))) : 200;
    },

    lemma() {
            return this.$parent.lemma[this.index];
    },

    click_left() {
      return this.$parent.click_left;
    },

    module() {
      return this.$parent.module;
    },

    sections() {
            return this.$parent.sections;
    },

    renderLean() {
      return this.$parent.renderLean;
    },

    refresh: {
      get() {
        return this.$parent.refresh;
      },
      set(value) {
        this.$parent.refresh = value;
      },
    },

    selectedIndex() {
        return this.$parent.selectedIndex;
    },

    class_imply() {
        return this.selectedIndex.equals([this.index, 'imply'])? 'focus': '';
    },

    class_name() {
        return this.selectedIndex.equals([this.index, 'name']) ? 'focus' : '';
    },

    class_comment() {
        return this.selectedIndex.equals([this.index, 'comment', null]) ? 'focus' : '';
    },

    proof_available() {
        return !!(this.proof || (this.$parent && typeof this.$parent.fetch_proof === 'function'));
    },

    proof_show() {
        return this.proof_available && !!this.proofOpen;
    },

    proof_button_text() {
        return this.proof_show? '«««' : '»»»';
    },

    proof_button_title() {
        return this.proof_show? 'click to collapse' : 'click to expand';
    },

    regexp_section() {
        return new RegExp(this.sections.join('|'));
    },

    open_lemma_sections() {
       var section = [];
       for (var open of this.$parent.open_sections) {
            if (open.fullmatch(this.regexp_section))
                section.push(open);
      }
      return section;
    },

    leanSourceCode() {
      return this.$parent.leanSourceCode(this.index);
    },

    lemmaName() {
      return this.$parent.lemmaName(this.index);
    },
  },

  mounted() {
      if (this.comment) {
          var markdownComment = new MarkdownParser();
          markdownComment.build(this.comment);
          this.markdownComment = markdownComment;
          this.commentTypesetKey++;
          this.typesetCommentMarkdown();
      }
  },

  methods: {
        /** Delete or Backspace on a lemma attribute token (focused span or text selection inside it). */
        maybeDeleteAttributeToken(event) {
            if (event.key !== 'Delete' && event.key !== 'Backspace')
                return false;
            var target = event.target;
            if (target.closest && target.closest('.cm-editor'))
                return false;
            var tag = target.tagName;
            if (tag === 'TEXTAREA' || tag === 'INPUT' || tag === 'SELECT')
                return false;

            var sel = window.getSelection();
            if (!sel.rangeCount)
                return false;

            var attrRow = event.currentTarget;
            if (!attrRow)
                return false;

            var lem = this.lemma;
            if (!lem || !lem.attribute)
                return false;

            var parts = attrRow.querySelectorAll('.lemma-attr-part');
            var ti = -1;

            if (sel.isCollapsed) {
                var p = null;
                var a = sel.anchorNode;
                if (a) {
                    var el = a.nodeType === 3 ? a.parentElement : a;
                    p = el.closest && el.closest('.lemma-attr-part');
                }
                if (!p || !attrRow.contains(p)) {
                    var tEl = target;
                    if (tEl.nodeType === 3)
                        tEl = tEl.parentElement;
                    p = tEl.closest && tEl.closest('.lemma-attr-part');
                }
                if (p && attrRow.contains(p))
                    ti = parseInt(p.getAttribute('data-attr-index'), 10);
            }
            else {
                var r = sel.getRangeAt(0);
                var a = sel.anchorNode;
                var f = sel.focusNode;
                var elA = a.nodeType === 3 ? a.parentElement : a;
                var elF = f.nodeType === 3 ? f.parentElement : f;
                var pa = elA.closest && elA.closest('.lemma-attr-part');
                var pf = elF.closest && elF.closest('.lemma-attr-part');

                if (pa && pa === pf && attrRow.contains(pa))
                    ti = parseInt(pa.getAttribute('data-attr-index'), 10);
                else {
                    var contained = [];
                    for (var j = 0; j < parts.length; j++) {
                        try {
                            if (!r.intersectsNode(parts[j]))
                                continue;
                        }
                        catch (e) {
                            continue;
                        }
                        var nr = document.createRange();
                        nr.selectNodeContents(parts[j]);
                        var fullyInside =
                            r.compareBoundaryPoints(Range.START_TO_START, nr) >= 0 &&
                            r.compareBoundaryPoints(Range.END_TO_END, nr) <= 0;
                        if (fullyInside)
                            contained.push(j);
                    }
                    if (contained.length === 1)
                        ti = contained[0];
                    else if (contained.length === 0) {
                        var t = sel.toString();
                        var hits = [];
                        for (var j = 0; j < parts.length; j++) {
                            try {
                                if (!r.intersectsNode(parts[j]))
                                    continue;
                            }
                            catch (e) {
                                continue;
                            }
                            var exp = String(lem.attribute[j]);
                            var visible = parts[j].textContent;
                            if (t === exp || t.trim() === exp || t.trim() === visible.trim())
                                hits.push(j);
                        }
                        if (hits.length === 1)
                            ti = hits[0];
                    }
                }
            }

            if (Number.isNaN(ti) || ti < 0 || ti >= lem.attribute.length)
                return false;

            event.preventDefault();
            event.stopPropagation();
            lem.attribute.splice(ti, 1);
            if (lem.attribute.length === 0)
                delete lem.attribute;
            sel.removeAllRanges();
            this.selectedIndex.clear();
            return true;
        },

        save() {
            this.$parent.save();
        },

        new_file() {
            this.$parent.new_file();
        },

        gather(latex) {
            if (latex && latex.isArray) {
                latex = latex.join(' \\\\\n');
                return `\\begin{gather}
${latex}
\\end{gather}`;
            }
            return latex;
        },

        implyDefsLatex() {
            return splitImplyLatex(this.imply?.latex).defs;
        },

        implyConclusionLatex() {
            return splitImplyLatex(this.imply?.latex).conclusion;
        },

        /** Fingerprint string already fetched for this picture. Empty until hover. */
        fingerprintOf(section, latexId) {
            return this.fingerprintText[`${section}|${latexId}`] || '';
        },

        /** Search page for this picture's infix fingerprint. */
        fingerprintHref(section, latexId) {
            const text = this.fingerprintOf(section, latexId);
            return text ? '?q=' + encodeURIComponent(text) + '&mode=lean' : '';
        },

        /** One row, when the pointer enters the picture. Not loaded at mount. */
        demandFingerprint(section, latexId) {
            const key = `${section}|${latexId}`;
            if (Object.prototype.hasOwnProperty.call(this.fingerprintText, key)) return;
            this.fingerprintText = { ...this.fingerprintText, [key]: '' };
            form_post('request/fingerprint', {
                module: this.module,
                lemma_id: this.index,
                section,
                latex_id: latexId,
            }).then(row => {
                const text = typeof row?.fingerprint === 'string' ? row.fingerprint : '';
                this.fingerprintText = { ...this.fingerprintText, [key]: text };
            }).catch(err => {
                console.error('[fingerprint]', err);
                const next = { ...this.fingerprintText };
                delete next[key];
                this.fingerprintText = next;
            });
        },

        /** Non-empty LaTeX for a proof step (array → gather). Falsy when missing. */
        proofLatex(code) {
            if (!code)
                return;
            return this.gather(code.latex) || undefined;
        },

        async Escape(code, indices) {
            // Read CM value before clearing `insert`: that unmounts `<renderLean>`
            // (v-if) and drops the leaf in `this.renderLean`.
            var leaf = getitem(this.renderLean, ...indices);
            var lean = leaf && leaf.editor ? leaf.editor.getValue() : code.lean;
            delete code.insert;
            if (lean != null && code.lean != lean) {
                code.lean = lean;
                var data = await form_post('request/latex', {lean});
                if (data) {
                    if (data.isArray) {
                        var [index, attr] = indices;
                        var lemma = this.$parent.lemma[index];
                        if (attr == 'given') {
                            var i = parseInt(indices[2]);
                            for (var j of range(data.length)) {
                                if (j) {
                                    if (data[j].latex) 
                                        lemma.given.insert(i + j, data[j]);
                                    else {
                                        var explicit = ranged(j, data.length).map(j => data[j].lean);
                                        if (lemma.explicit)
                                            explicit.push(lemma.explicit);
                                        lemma.explicit = explicit.join('\n');
                                        break;
                                    }
                                }
                                else
                                    Object.assign(code, data[j]);
                            }
                        }
                        else {
                            lemma.imply = data.pop();
                            var i = 0;
                            for (var j of range(data.length)) {
                                if (data[j].latex) {
                                    if (!lemma.given)
                                        lemma.given = [];
                                    lemma.given.push(data[j]);
                                }
                                else {
                                    var {lean} = data[j];
                                    if (lean.startsWith('[')) {
                                        if (lemma.instImplicit)
                                            lemma.instImplicit += '\n' + lean;
                                        else
                                            lemma.instImplicit = lean;
                                    }
                                    else if (lean.startsWith('{')) {
                                        if (lemma.implicit)
                                            lemma.implicit += '\n' + lean;
                                        else
                                            lemma.implicit = lean;
                                    }
                                    else if (lean.startsWith('(')) {
                                        if (lemma.explicit)
                                            lemma.explicit += '\n' + lean;
                                        else
                                            lemma.explicit = lean;
                                    }
                                }
                            }
                        }
                    }
                    else {
                        var {latex, error} = data;
                        if (latex)
                            code.latex = latex;
                        else if (error)
                            code.latex = error;
                    }
                }
            }
            this.click_left();
        },

        click_select(event) {
            var {target} = event;
            var {index} = this;
            // Each row's KaTeX lives in `<div class="latex-hover"><p v-latex>…</p></div>`,
            // so the nearest DIV ancestor is the wrapper, not the given/imply host.
            // Only clicks on the rendered latex paragraph select a row.
            var p = target.closest && target.closest('p');
            if (!p)
                return;
            // Given rows carry their index on the host DIV; the imply host has none.
            var host = p.closest('div[index]');
            var i = host ? host.getAttribute('index') : null;
            this.$parent.selectedIndex.array_assign(i == null? [index, 'imply']: [index, 'given', i]);
            console.log('click_select(event) in lemma.vue', this.selectedIndex);
        },

        click_proof() {
            if (this.$parent && typeof this.$parent.toggle_proof === 'function')
                this.$parent.toggle_proof(this.index);
        },

        async keydown_div(event) {
            var {key, target} = event;
            switch (key) {
            case 'Insert':
                var {index, given, imply} = this;
                var div = target;
                while (div.tagName != 'DIV')
                    div = div.parentElement;
                var i = div.getAttribute('index');
                if (i == null) {
                    if (target.tagName == 'TEXTAREA')
                        return;
                    imply.insert = true;
                }
                else
                    given[i].insert = true;
                break;
            case 'Escape':
                var {index, given, imply} = this;
                // After Insert, focus is inside CodeMirror; `target` is a CM node.
                // `currentTarget` is the given/imply host that owns @keydown.
                var div = event.currentTarget;
                var i = div.getAttribute('index');
                if (i == null) {
                    if (target.tagName == 'SPAN')
                        return;
                    await this.Escape(imply, [index, 'imply']);
                }
                else if (this.lemma)
                    await this.Escape(given[i], [index, 'given', i]);
                else
                    break;
                // Vue `v-if=…insert` removes the editor; do not leanCode.remove().
                break;
            case 'Delete':
                var {index, given} = this;
                if (target.tagName == 'TEXTAREA')
                    return;
                if (target.className == 'focus' && target.parentElement.className == 'lemma') {
                    var {lemma} = this.$parent;
                    if (lemma.length > 1) {
                        var {renderLean} = this.$parent;
                        // for (var i of reversed(range(index, lemma.length - 1))) {
                        for (var i of range(index, lemma.length - 1)) {
                            var {instImplicit, implicit, strictImplicit, explicit, given, proof} = renderLean[i];
                            if (instImplicit)
                                instImplicit.update(renderLean[i + 1].instImplicit);
                            if (implicit)
                                implicit.update(renderLean[i + 1].implicit);
                            if (strictImplicit)
                                strictImplicit.update(renderLean[i + 1].strictImplicit);
                            if (given)
                                given.update(renderLean[i + 1].given);
                            if (explicit)
                                explicit.update(renderLean[i + 1].explicit);
                            if (proof) {
                                var attr = proof.by? 'by' : proof.calc? 'calc' : '';
                                var next_proof = renderLean[i + 1].proof;
                                var next_attr = next_proof.by? 'by' : next_proof.calc? 'calc' : '';
                                if (attr != next_attr) {
                                    if (attr) {
                                        var proofValue = proof[attr];
                                        delete proof[attr];
                                    }
                                    else {
                                        var proofValue = [...proof];
                                        proof.clear();
                                    }
                                    attr = next_attr;
                                    if (attr) {
                                        proof[attr] = [];
                                        for (var j of range(proofValue.length)) {
                                            proof[attr][j] = proofValue[j];
                                        }
                                    }
                                    else {
                                        for (var j of range(proofValue.length)) {
                                            proof[j] = proofValue[j];
                                        }
                                    }
                                }
                                if (attr){
                                    for (var j of range(proof[attr].length)) {
                                        proof[attr][j].update(next_proof[attr][j]);
                                    }
                                }
                                else {
                                    for (var j of range(proof.length)) {
                                        proof[j].update(next_proof[j]);
                                    }
                                }
                            }
                        }
                        lemma.delete(index);
                        if (lemma.length == 1)
                            lemma[0].name = 'main';
                    }
                    return;
                }
                if (!given)
                    return;
                var i = target.getAttribute('index');
                given.delete(i);
                if (given.length == i) {
                    var back = given.back();
                    if (back) {
                        back.lean += ' :';
                        back.latex = back.latex.replace(/(\$\}\\\])$/, ' :$1');
                    }
                    else {
                        var {lemma} = this;
                        delete lemma.given;
                        if (!lemma.explicit) {
                            var key = null;
                            if (lemma.implicit)
                                key = 'implicit';
                            else if (lemma.strictImplicit)
                                key = 'strictImplicit';
                            else if (lemma.instImplicit)
                                key = 'instImplicit';
                            else
                                return;
                            var word = ' :';
                            lemma[key] += word;
                            this.renderLean[index][key].append(word);
                        }
                    }
                }
                break;
            case 'F5':
                console.log('F5');
                event.preventDefault();
                break;
            case 's':
                if (event.ctrlKey) {
                    this.save();
                    event.preventDefault();
                }
                break;
            case 'w':
            case 'W':
                if (event.altKey && event.shiftKey) {
                    event.preventDefault();
                    this.openContainingFolder();
                }
                break;
            }
        },

        async keydown_input(event) {
            var {key, target} = event;
            switch (key) {
            case 'Enter':
                var {selectionStart, selectionEnd, value} = target;
                if (selectionStart == selectionEnd && value.length == selectionStart) {
                    var {lemma} = this.$parent;
                    if (!lemma[this.index].instImplicit)
                        lemma[this.index].instImplicit = "[]";
                }
                event.preventDefault();
                break;
            case 'w':
            case 'W':
                if (event.altKey && event.shiftKey) {
                    event.preventDefault();
                    this.openContainingFolder();
                }
                break;
            }
        },

        openContainingFolder() {
            this.$parent.openContainingFolder();
        },

        click_select_comment(event) {
            this.$parent.selectedIndex.array_assign([this.index, 'comment', null]);
            event.currentTarget.focus();
        },

        /** Native textarea. `this.commentTextarea` stays `{}` because `$mounted` only tracks child components. */
        commentTextareaEl() {
            var slot = this.$refs && this.$refs.commentTextarea;
            if (slot && slot.value instanceof HTMLTextAreaElement)
                return slot.value;
            var root = this.$el;
            if (root && root.querySelector)
                return root.querySelector('textarea.green');
        },

        exitCommentEdit(event) {
            if (!this.commentEditMode || !this.markdownComment)
                return;
            event.preventDefault();
            event.stopPropagation();
            this.commentEditMode = false;
            this.rebuildMarkdownComment();
            var host = event.currentTarget;
            if (!host || !host.classList || !host.classList.contains('lemma-comment'))
                host = host && host.closest ? host.closest('.lemma-comment') : null;
            this.$nextTick(() => {
                if (host && host.focus)
                    host.focus();
            });
        },

        keydown_comment(event) {
            var {key, target} = event;
            if (key === 'Escape') {
                this.exitCommentEdit(event);
                return;
            }
            if (key !== 'Insert')
                return;
            if (this.commentEditMode && (target.tagName === 'TEXTAREA' || target.closest && target.closest('textarea')))
                return;
            if (!this.markdownComment)
                return;
            if (this.commentEditMode)
                return;
            event.preventDefault();
            this.commentEditMode = true;
            this.$nextTick(() => {
                var ta = this.commentTextareaEl();
                if (!ta)
                    return;
                ta.focus();
                var n = ta.value.length;
                ta.setSelectionRange(n, n);
            });
        },

        inputComment(event) {
            this.lemma.comment = event.target.value;
        },

        inputWrapper(event) {
            this.lemma.wrapper = event.target.value;
        },

        rebuildMarkdownComment() {
            if (!this.lemma.comment)
                return;
            var md = new MarkdownParser();
            md.build(this.lemma.comment);
            this.markdownComment = md;
            this.commentTypesetKey++;
            this.typesetCommentMarkdown();
        },

        /**
         * Docstring path uses v-html (not MarkdownLatex SFCs). Prefer v-latex on
         * the markdown div; also retry renderMathInElement in case the first
         * paint races the leaf or katex auto-render.
         */
        typesetCommentMarkdown(tries = 0) {
            this.$nextTick(() => {
                requestAnimationFrame(() => {
                    var el = this.$el && this.$el.querySelector
                        ? this.$el.querySelector('.lemma-comment-markdown')
                        : null;
                    if ((!el || typeof renderMathInElement !== 'function') && tries < 90) {
                        requestAnimationFrame(() => this.typesetCommentMarkdown(tries + 1));
                        return;
                    }
                    if (!el || typeof renderMathInElement !== 'function')
                        return;
                    renderMathInElement(el, {
                        delimiters: [
                            { left: "$$", right: "$$", display: true },
                            { left: "\\[", right: "\\]", display: true },
                            { left: "$", right: "$", display: false },
                            { left: "\\(", right: "\\)", display: false }
                        ],
                        throwOnError: false,
                        errorColor: "#ff0000"
                    });
                });
            });
        },

        async keydown_textarea(event) {
            var {key, target} = event;
            switch (key) {
            case 'Escape':
                this.exitCommentEdit(event);
                break;
            case 's':
                if (event.ctrlKey) {
                    this.save();
                    event.preventDefault();
                }
                break;
            case 'w':
            case 'W':
                if (event.altKey && event.shiftKey) {
                    event.preventDefault();
                    this.openContainingFolder();
                }
                break;
            }
        },

        class_given(i){
            return this.selectedIndex.equals([this.index, 'given', i])? 'focus': '';
        },

        style_select(value) {
            return `width: ${value.length / 2 + 0.5}em`;
        },

        get_proof_list(proof) {
            return proof.by?? proof.calc?? proof;
        },

        get_index(index, i) {
            var {proof} = this;
            index = [index, 'proof'];
            var by = proof.by? 'by' : proof.calc? 'calc' : '';
            if (by) {
                index.push(by);
                proof = proof[by];
            }
            if (i < 0)
                i += proof.length;
            index.push(i);
            if (i < proof.length)
                return index;
        },
  },

  directives: {
        clipboard,
        latex
  },
});

const {
  $refs,
  markdownComment,
  commentEditMode,
  commentTypesetKey,
  accessibilities,
  comment_rows,
  comment_cols,
  wrapper_rows,
  wrapper_cols,
  module,
  refresh,
  class_imply,
  class_name,
  class_comment,
  proof_available,
  proof_show,
  proof_button_text,
  proof_button_title,
  leanSourceCode,
  lemmaName,
  click_proof,
  maybeDeleteAttributeToken,
  gather,
  proofLatex,
  implyDefsLatex,
  implyConclusionLatex,
  fingerprintOf,
  fingerprintHref,
  demandFingerprint,
  click_select,
  keydown_div,
  keydown_input,
  click_select_comment,
  keydown_comment,
  inputComment,
  inputWrapper,
  keydown_textarea,
  class_given,
  style_select,
  get_proof_list,
  get_index,
} = self.globals;
</script>

<style scoped>

select {
    color: blue;
    outline: none;
    background-color: transparent;
    box-shadow: none;
    border: none;
    padding: 0;

    -webkit-appearance: none;
    -moz-appearance: none;
    appearance: none;
    font-size: inherit;
    font-family: inherit;
    font-weight: inherit;
    font-style: inherit;
}

div {
    caret-color: transparent;
}

span.blue {
    color: blue;
}

button.transparent {
    background-color: inherit;
    border-style: none;
    outline: none;
}

button.transparent:hover {
    background-color: red;
}

.lemma-attr-part {
    user-select: text;
}

.lemma-attr-part:focus {
    outline: 1px dotted #888;
    outline-offset: 1px;
}

.green {
    color: green;
}

/* KaTeX positions .tag with absolute right: 0 inside .katex-html, which spans the viewport, so a
   wide formula overlaps the tag and the tag stays at the viewport edge. A flex row keeps the tag in
   flow so the formula + tag width drives .katex-html: when they fit, the auto margins center the
   formula and pin the tag to the right edge; when they overflow, .katex-html grows to
   max-content, the formula starts at the left and the tag follows it for horizontal scrolling. */
:deep(.katex-display > .katex > .katex-html:has(> .tag):not(:has(> .newline))) {
    display: flex;
    align-items: baseline;
    width: max-content;
    min-width: 100%;
}

:deep(.katex-display > .katex > .katex-html:has(> .tag):not(:has(> .newline)) > .base:first-child) {
    margin-left: auto;
}

:deep(.katex-display > .katex > .katex-html:has(> .tag):not(:has(> .newline)) > .tag) {
    position: static;
    right: auto;
    left: auto;
    margin-left: auto;
    padding-left: 1em;
}

.imply-defs {
    margin-bottom: 0;
}

.imply-conclusion {
    margin-top: 0;
}

.imply-defs :deep(.katex-display) {
    margin-bottom: 0;
}

.imply-conclusion :deep(.katex-display) {
    margin-top: 0;
}

.latex-hover {
    position: relative;
}

.latex-hover .fingerprint {
    display: none;
    position: absolute;
    z-index: 8;
    left: 0;
    top: calc(100% - 0.15em);
    max-width: min(52em, 90vw);
    box-sizing: border-box;
    margin: 0;
    padding: 0.25em 0.55em;
    border: 1px solid #ccc;
    background: #fffef4;
    color: #222;
    font: 12px/1.45 Consolas, ui-monospace, monospace;
    white-space: pre-wrap;
    overflow-wrap: anywhere;
    user-select: text;
    cursor: pointer;
    text-decoration: none;
}

.latex-hover .fingerprint:hover {
    border-color: #1a73e8;
    color: #1a73e8;
}

.latex-hover:hover .fingerprint {
    display: block;
}

pre.lemma-comment-text {
    margin: 0;
    padding: 0;
    border: none;
    background: transparent;
    font-style: normal;
    font-size: 1em;
    font-weight: normal;
    font-family: Consolas, monospace;
    white-space: pre-wrap;
}

.orange {
    color: orange;
}

div.focus {
    outline: 2px dotted red;
    /* background-color: white; */
}

textarea{
	font-style: normal;
	font-size: 1em;
	font-weight: normal;
	font-family: Consolas;

	background: transparent;
	resize: none;
	border: none;
	border-style: none;
	padding: 0px 0px 0px 0px;
	
	display: block;
	overflow: hidden;
}

textarea:focus {
	outline: none;
	caret-color: rgb(127, 0, 85);
}

.lemma-comment-markdown {
    font-family: Consolas, monospace;
    white-space: normal;
}
.lemma-comment-markdown :deep(table) {
    border-collapse: collapse;
    margin: 0.25em 0;
}
.lemma-comment-markdown :deep(td),
.lemma-comment-markdown :deep(th) {
    padding: 0.2em 0.6em;
}
</style>
