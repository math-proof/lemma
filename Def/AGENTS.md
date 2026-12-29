# Def

- Holds `def` declarations only. Other declaration kinds have their own sibling folder (see the parent [root](../AGENTS.md)).
- Maintain LaTeX rendering for proofs produced by the echo tactics. `Def/Tactic/Echo.lean` writes each goal and hypothesis through `Expr.toLatex` in `Def/Lean/PrettyPrinter/Latex/`. When a definition changes how it elaborates, update that printer so echo still renders it.
- Everything else is inherited from the parent `AGENTS.md`.

## Creating definitions with defPath.js and defMove.js

1. Check for an existing declaration. Draft a new definition with its imports in `tmp/` and run `node scripts/defPath.js tmp/NewDef.lean` from the repository root. Without a name, the script reports the canonical path for every definition.
2. Resolve warnings and rerun `defPath.js` after changing the namespace, binders or signature. Use the reported path for the final module. For an existing source, check callers as described below before moving anything.
3. Preview the move, then run it with verification enabled. Replace `Namespace.newDef` with the fully qualified declaration name. Without `--def`, `defMove.js` moves only the first definition.

```bash
node scripts/defMove.js tmp/NewDef.lean --def Namespace.newDef --dry-run
node scripts/defMove.js tmp/NewDef.lean --def Namespace.newDef
```

4. Run `defPath.js` on the destination and any remaining source. Check that each definition matches its path, review imports and warnings, and build the destination and affected callers. Check non-Lean references separately, including module names embedded in scripts.

### Temporary NDArray path convention

Until `NDArray` is renamed to `Tensor` and the old `Tensor` is retired, replace every occurrence of `NDArray` in the path reported by `defPath.js` with `Tensor`, including in the filename. Keep the current Lean declaration names and types unchanged. Apply this rule when creating, moving and checking definitions.

When the substitution changes the destination, pass the adjusted dotted module name with `--to` in both the `defMove.js` preview and the actual move. Compare the adjusted path with the final file when reviewing `defPath.js` output.

## Checking callers with blast_radius.js

Before moving or retiring a module, record its direct callers and the endpoints of its import chains. Run from the repository root with the Lean file path or dotted module name.

```bash
mkdir -p tmp
node scripts/blast_radius.js Def/Finset/FinsetReal.lean > tmp/distanceSet-direct.txt
node scripts/blast_radius.js --deep Def.Finset.FinsetReal > tmp/distanceSet-deep.txt
```

The script follows imports. For a rename, also search for references to the declaration itself. After the move, check the saved callers for stale imports and rebuild affected modules, including callers that no longer import the new file.

```bash
node scripts/blast_radius.js --build Def/Finset/FinsetReal.lean
node scripts/blast_radius.js --deep --build Def.Finset.FinsetReal
```

`--build` builds the selected callers sequentially. If the list is empty, it builds the input module itself.
