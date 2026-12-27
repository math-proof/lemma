# Recurrent tree-position transformer classifier

PyTorch classifier whose nodes carry a tree positional embedding of fixed width `d`. There is no maximum depth `k`.

## Preparing data

New classifiers use the 25 alphabetical labels in `sections.LEMMA_SECTIONS`.
Rebuild training data after section moves. Keep SimpleGraph for files still there.
When migrating a checkpoint, copy classifier weight and bias rows by saved label
name, initialize any new rows, and fine-tune on regenerated labels. Drop retired
rows and reset the classifier optimizer state. Loading an old label map preserves
its original order and does not migrate the weights.

Run `node scripts/buildTraining.js` from the repository root to write comment-free
signature trees with `head` and `args` to `patch/training.jsonl`. To inspect one
section without replacing that file, run `node scripts/buildTraining.js --probe Lemma/Vector`.

For a stratified train/test split with `kind` and `children` trees, run
`node scripts/buildDataset.js --output-dir patch/tmp/split`. Both builders default
to the same training filename, so choose separate output directories to keep both formats.

## Node embedding

- An internal node is a Lean* constructor. Its node embedding is a lookup-table row for that class.
- A leaf holds source text: a variable name, a function name, a string, or a digits constant. Its head is tokenized and read by a GRU.
- A constructor with no children still uses the lookup table, because its head is the class name rather than source text.

## Embedding

- The root embedding `x[0]` is a learned vector of shape `(d,)`.
- The tree has two kinds of directed edges: parent to its first child, and child to its right sibling.
- The first child applies the typed map `D`. A later child applies the typed map `S` to its left sibling.
- `K` is the number of Lean* constructors, 231, including `Lean` and `LeanToken`.
- The weights are factorized by input type `t_i` and output type `t_o`:
  - weight of `D` = `I_d[t_i] @ O_d[t_o]`
  - weight of `S` = `I_s[t_i] @ O_s[t_o]`
- Each factor is orthogonal, from the Cayley transform of a skew-symmetric matrix. The product is therefore orthogonal and invertible, and the inverse is the transpose.
- `U` is the inverse of the current typed edge map, including during training. It is not trained separately.
- The first coordinate of the sibling bias is strictly positive, so a sibling step is not the identity.
- An optional activation must be invertible, such as leaky ReLU.
- A node's absolute embedding composes these edge maps along the path from the root. The width stays `d`.
- `regularization()` penalizes the four factor tables.

## Classifier

`TreeTransformerClassifier` is the Hugging Face architecture `tree_transformer.model.TreeTransformerClassifier`. It adds the absolute tree embedding to the projected node features once, before the first layer. `pos_dim`, `d_model`, and `hidden_size` are equal, so the position embedding is added with no extra projection.

The composition of the inverse and forward typed maps along the UD path from one node to another is applied to the root embedding. That relative vector is added to the key and to the value of the pair: `K += K'` and `V += V'`. It depends on both the query and the key, so the addition is done inside attention rather than on one shared `K`. `K'` has shape `(batch_size, seq_length, seq_length, hidden_dim)`. There is no `rel_proj` onto the attention heads.

## Tree format

Each batch is:

- `features`: `(B, N, F)` node features
- `parent`: `(B, N)` parent index in the same tree, `-1` at the root and on padding
- `child_index`: `(B, N)` index of the node among its siblings, `-1` at the root
- `type_ids`: `(B, N)` Lean* class index. Optional; omitted types are 0
- `mask`: `(B, N)` true on real nodes

`collate_trees` fills `type_ids` from each node `head`. A constructor head uses its Lean* class, including when a decoration is appended. A leaf whose head is source text uses `LeanToken`.

## Check

From the `patch` folder, with a Python that has PyTorch:

```
python -m tree_transformer.check
```
