module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.PadicQpCompletion
open scoped Padic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[padic_withValRingEquiv_ratEmbed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PadicQpCompletion.lean)
-/
@[path]
private lemma main
  {p : ℕ}
  [hp : Fact p.Prime]
  {q : ℚ} :
-- imply
  (Padic.withValRingEquiv (p := p)) (ratEmbedPadicCompletion p q) = (q : ℚ_[p]) := by
-- proof
  show (Padic.withValRingEquiv (p := p))
    (↑((WithVal.equiv (Rat.padicValuation p)).symm q) : (Rat.padicValuation p).Completion) =
    (q : ℚ_[p])
  have heq : ∀ x : (Rat.padicValuation p).Completion,
    Padic.withValUniformEquiv x = Padic.withValRingEquiv x := by
    intro x
    exact congr_fun (congrArg Equiv.toFun
      (Padic.toEquiv_withValUniformEquiv_eq_toEquiv_withValRingEquiv (p := p))) x
  rw [← heq, Padic.withValUniformEquiv_cast_apply]
  simp


/--
[padic_withValRingEquiv_ratEmbed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PadicQpCompletion.lean)
-/
public abbrev padic_withValRingEquiv_ratEmbed := @_root_.main

/--
[thm_8_1_padic_completion](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PadicQpCompletion.lean)
-/
@[path]
private lemma thm_8_1_padic_completion_path
  {p : ℕ}
  [hp : Fact p.Prime] :
-- imply
  ∃ (π : (Rat.padicValuation p).Completion ≃+* ℚ_[p]), ∀ (q : ℚ), ‖π (ratEmbedPadicCompletion p q)‖ = padicNorm p q :=
-- proof
  ⟨Padic.withValRingEquiv, fun q => by
    rw [main]; exact Padic.eq_padicNorm q⟩


-- created on 2026-10-23
-- updated on 2026-12-30