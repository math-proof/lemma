module
public import Initialize.Tactic.Attr.Basic
public import Structure.Combinatorics.FractalSequence
open MetaMathlibExt


/--
[FractalSequence.pos_injective](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/FractalSequence.lean)
-/
@[path]
private lemma pos_injective
  {X : FractalSequence}
  {i : ℕ} :
-- imply
  Function.Injective (X.pos i) :=
-- proof
  (X.pos_strict i).injective

/--
[FractalSequence.infinite_occurrences](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/FractalSequence.lean)
-/
@[path]
private lemma main
  {X : FractalSequence}
  {i : ℕ} :
-- imply
  Set.Infinite {n | X.seq n = i + 1} := by
-- proof
  have hf : Function.Injective
    (fun j => (⟨X.pos i j, X.pos_sound i j⟩ : {n // X.seq n = i + 1})) := by
    intro a b hab
    exact (X.pos_strict i).injective (congrArg Subtype.val hab)
  exact Set.infinite_coe_iff.mp (Infinite.of_injective _ hf)


-- created on 2026-10-20
-- updated on 2026-12-10
