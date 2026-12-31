import Mathlib
import Initialize.Tactic.Attr.Basic


/--
[RingEquiv_false_of_apply_eq_X_pow_of_apply_eq_X](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_RingEquiv_false_of_apply_eq_X_pow_of_apply_eq_X.lean)
-/
@[path]
private lemma main
  {p : ℕ}
  {k : Type v} [CommRing k] [Nontrivial k]
  {R : Type u} [CommRing R]
  {a b : R}
-- given
  (h₀ : p ≥ 2)
  (e₀ e₁ : R ≃+* Polynomial k)
  (h₁ : e₀ a = Polynomial.X)
  (h₂ : e₀ b = Polynomial.X ^ p)
  (h₃ : e₁ b = Polynomial.X)
  (h₄ : e₁ a = Polynomial.X ^ p) :
-- imply
  False := by
-- proof
  have ha : e₀.symm Polynomial.X = a := by rw [← h₁, e₀.symm_apply_apply]
  have hb : e₀.symm (Polynomial.X ^ p) = b := by rw [← h₂, e₀.symm_apply_apply]
  have h1 : (e₀.symm.trans e₁) (Polynomial.X ^ p) = Polynomial.X := by
    rw [RingEquiv.trans_apply, hb, h₃]
  have h2 : (e₀.symm.trans e₁) (Polynomial.X ^ p) = Polynomial.X ^ (p * p) := by
    rw [map_pow, RingEquiv.trans_apply, ha, h₄, ← pow_mul]
  have h3 := congrArg Polynomial.natDegree (h1.symm.trans h2)
  rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] at h3
  have h4 : 2 * p ≥ 2 * p := Nat.mul_le_mul h₀ h₀
  omega


-- created on 2026-10-05
