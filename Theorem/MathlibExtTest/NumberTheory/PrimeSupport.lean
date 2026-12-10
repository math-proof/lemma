/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExtTest/NumberTheory/PrimeSupport.lean -/
module

public import Def.NumberTheory.PrimeSupport
public import Lemma.Nat.PrimeSupport
public import Mathlib.Tactic.NormNum

public section

example (n : ℕ) : Nat.SamePrimeSupport n n :=
  Nat.PrimeSupport.samePrimeSupport_refl (a := n)

example {a b c : ℕ} (hab : Nat.SamePrimeSupport a b)
    (hbc : Nat.SamePrimeSupport b c) : Nat.SamePrimeSupport c a :=
  Nat.PrimeSupport.samePrimeSupport_symm (Nat.PrimeSupport hab hbc)

example : ¬ Nat.SamePrimeSupport 0 1 := by
  intro h
  have h2 : 2 ∣ 1 := (h 2 Nat.prime_two).mp (dvd_zero 2)
  norm_num at h2

example : Nat.SamePrimeSupport 12 18 := by
  intro p hp
  change (p ∣ 2 * 2 * 3) ↔ (p ∣ 2 * 3 * 3)
  simp only [hp.dvd_mul]
  tauto

