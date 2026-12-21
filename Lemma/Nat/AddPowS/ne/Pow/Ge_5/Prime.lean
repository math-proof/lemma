import Lemma.Int.Any_IsFreyTriple.EqAddPowS.Ge_5.Prime
import Lemma.Nat.ΔFreyCurve.eq.DivPowS.EqAddPowS
import Lemma.Nat.NotIsFreyTriple.IsEllipticFreyCurve
import Mathlib.NumberTheory.FLT.Basic
open Int Nat


/--
Partial port of [FreyPackage.fermatLastTheoremFor_of_five_le](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_FreyPackage_fermatLastTheoremFor_of_five_le.lean).
The normalized triple gives an elliptic Frey curve. The contradiction uses
the Mazur and Wiles results on its Galois representation.
-/
@[path]
private lemma main
  [NeZero (a : ℕ)] [NeZero (b : ℕ)] [NeZero (c : ℕ)]
  {p : ℕ}
-- given
  (h₀ : p.Prime)
  (h₁ : p ≥ 5) :
-- imply
  a ^ p + b ^ p ≠ c ^ p := by
-- proof
  refine (fermatLastTheoremFor_iff_int (n := p)).mpr ?_ a b c (NeZero.ne a) (NeZero.ne b) (NeZero.ne c)
  intro a b c ha hb hc H
  have : NeZero a := ⟨ha⟩
  have : NeZero b := ⟨hb⟩
  have : NeZero c := ⟨hc⟩
  obtain ⟨x, y, z, h⟩ := Any_IsFreyTriple.EqAddPowS.Ge_5.Prime h₀ h₁ H
  refine NotIsFreyTriple.IsEllipticFreyCurve ?_ h
  obtain ⟨hx, hy, hz, _, _, heq, _⟩ := h
  constructor
  rw [ΔFreyCurve.eq.DivPowS.EqAddPowS heq, isUnit_iff_ne_zero]
  exact div_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by exact_mod_cast hx)
    (by exact_mod_cast hy)) (by exact_mod_cast hz))) (by norm_num)


-- created on 2026-12-21
