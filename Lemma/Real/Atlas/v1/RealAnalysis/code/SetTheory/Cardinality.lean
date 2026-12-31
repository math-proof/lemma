import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.RealAnalysis.code.SetTheory.Cardinality
open SetTheory SetTheory.Cardinality


open SetTheory.Cardinality

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/--
[n_lt_two_pow_n](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Cardinality.lean)
-/
@[path]
private lemma n_lt_two_pow_n
  {n : ℕ} :
-- imply
  n < 2 ^ n := by
-- proof
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 2 ^ n ≥ 1 := Nat.one_le_two_pow
    calc n + 1
      _ < 2 ^ n + 1 := by omega
      _ ≤ 2 ^ n + 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by rw [pow_succ]; omega


/--
[cantor_cardinal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Cardinality.lean)
-/
@[path]
private lemma cantor_cardinal
  {α : Type*} :
-- imply
  Cardinal.mk α < Cardinal.mk (Set α) := by
-- proof
  rw [Cardinal.mk_set]
  exact Cardinal.cantor (Cardinal.mk α)


/--
[cantor_schroeder_bernstein](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/SetTheory/Cardinality.lean)
-/
@[path]
private lemma cantor_schroeder_bernstein
  {α β : Type}
  {f : α → β}
  {g : β → α}
-- given
  (hf : Function.Injective f)
  (hg : Function.Injective g) :
-- imply
  Nonempty (α ≃ β) :=
-- proof
  Function.Embedding.antisymm ⟨f, hf⟩ ⟨g, hg⟩


-- created on 2026-10-23
