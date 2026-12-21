import Initialize.Tactic.Attr.Basic


/--
Ported from [FreyPackage.gcdab_eq_gcdac](https://github.com/anthropics/fermats-last-theorem/blob/main/Definitions/Def_FLTPrelim_FreyPackage.lean).
Copyright (c) 2024 Kevin Buzzard, Ruben Van de Velde, Pietro Monticone.
Released under the Apache License 2.0.
-/
@[path]
private lemma main
  [NeZero (p : ℕ)]
  {a b c : ℤ}
-- given
  (h : a ^ p + b ^ p = c ^ p) :
-- imply
  a.gcd b = a.gcd c := by
-- proof
  have h_dvd : gcd a b ∣ gcd a c := by
    apply dvd_gcd (gcd_dvd_left a b)
    rw [← Int.pow_dvd_pow_iff (NeZero.ne p), ← h]
    apply dvd_add <;> rw [Int.pow_dvd_pow_iff (NeZero.ne p)]
    · exact gcd_dvd_left a b
    · exact gcd_dvd_right a b
  have h_rev : gcd a c ∣ gcd a b := by
    apply dvd_gcd (gcd_dvd_left a c)
    have h2 : b ^ p = c ^ p - a ^ p := eq_sub_of_add_eq' h
    rw [← Int.pow_dvd_pow_iff (NeZero.ne p), h2]
    apply dvd_add
    ·
      rw [Int.pow_dvd_pow_iff (NeZero.ne p)]
      apply gcd_dvd_right a c
    ·
      rw [dvd_neg, Int.pow_dvd_pow_iff (NeZero.ne p)]
      apply gcd_dvd_left a c
  change _ ∣ (a.gcd c : ℤ) at h_dvd
  apply Int.ofNat_dvd.1 at h_rev
  apply Int.ofNat_dvd.1 at h_dvd
  exact Nat.dvd_antisymm h_dvd h_rev


-- created on 2026-12-21
