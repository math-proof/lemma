import assert from 'node:assert/strict';
import test from 'node:test';
import { LeanParser } from '../../server/parser/lean.js';
import { scanImportsAndOpens } from '../lint/headerRules.js';

for (const separator of [' ', '\n']) {
    test(`local opens with separator ${JSON.stringify(separator)}`, () => {
        const source = `open Lean in${separator}open scoped Nat in${separator}def f := 1\ndef g := 2\n`;
        const tree = new LeanParser().build(source);
        const [outer, following] = tree.args;
        const inner = outer.localCommand;
        assert.equal(inner.parent, outer);
        assert.equal(inner.scoped, true);
        assert.equal(inner.localCommand.constructor.name, 'LeanDef');
        assert.equal(inner.localCommand.parent, inner);
        assert.equal(following.constructor.name, 'LeanDef');
        assert.equal(String(tree), source);
    });
}

test('header scan excludes inline and multiline local opens from module scope', () => {
    const lines = ['open Lean in def f := 1', 'open scoped Nat in', 'def g := 2', 'open Finset'];
    const scan = scanImportsAndOpens({ raw: lines, code: lines });
    assert.deepEqual([...scan.opened], ['Finset']);
    assert.deepEqual([...scan.scoped], []);
    assert.deepEqual(scan.openEntries.map(({ name, local }) => [name, local]), [
        ['Lean', true], ['Nat', true], ['Finset', false],
    ]);
});
