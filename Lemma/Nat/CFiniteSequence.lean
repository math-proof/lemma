module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.CFiniteSequence
open MetaMathlibExt


/--
[isIntegerCFiniteSequence_of_isSolution](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/CFiniteSequence.lean)
-/
@[path]
private lemma main
  {E : LinearRecurrence ℤ}
  {s : ℕ → ℤ}
-- given
  (h : E.IsSolution s) :
-- imply
  IsIntegerCFiniteSequence s :=
-- proof
  ⟨E.order, 0, E.coeffs, fun n _ => h n⟩

/--
[isSolution_tail_of_cFiniteWitness](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/CFiniteSequence.lean)
-/
@[path]
private lemma isSolution_tail_of_cFiniteWitness
  {s : ℕ → ℤ}
  {p q : ℕ}
  {c : Fin p → ℤ}
-- given
  (h : ∀ n, q ≤ n → s (n + p) = ∑ i : Fin p, c ⟨i, i.isLt⟩ * s (n + (i : ℕ))) :
-- imply
  (LinearRecurrence.mk p c).IsSolution (fun n => s (n + q)) := by
-- proof
  intro n
  have hn : q ≤ n + q := by omega
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h (n + q) hn

/--
[IsIntegerCFiniteSequence.exists_isSolution_tail](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/CFiniteSequence.lean)
-/
@[path]
private lemma exists_isSolution_tail
  {s : ℕ → ℤ}
-- given
  (h : IsIntegerCFiniteSequence s) :
-- imply
  ∃ (E : LinearRecurrence ℤ) (q : ℕ), E.IsSolution (fun n => s (n + q)) := by
-- proof
  obtain ⟨p, q, c, hc⟩ := h
  exact ⟨LinearRecurrence.mk p c, q, isSolution_tail_of_cFiniteWitness hc⟩


-- created on 2026-10-20
-- updated on 2026-12-12
