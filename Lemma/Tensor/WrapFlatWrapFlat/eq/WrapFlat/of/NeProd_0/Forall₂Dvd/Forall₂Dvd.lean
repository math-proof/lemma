import Lemma.Tensor.WrapFlat.eq.WrapFlatMod.of.EqLengthS
open Tensor


@[path]
private lemma main
  {s u o : List ℕ}
-- given
  (i : ℕ)
  (hsm : List.Forall₂ (fun a b => a ∣ b) s u)
  (hmo : List.Forall₂ (fun a b => a ∣ b) u o)
  (hmid : u.prod ≠ 0) :
-- imply
  List.wrapFlat s u (List.wrapFlat u o i) = List.wrapFlat s o i := by
-- proof
  induction hsm generalizing o i with
  | nil =>
    cases hmo
    simp [List.wrapFlat]
  | @cons n m s u hnm _ ih =>
    cases hmo with
    | @cons _ k _ tout hmk hmo =>
      have hm : m ≠ 0 := by
        intro hz
        simp [hz] at hmid
      have hmt : u.prod ≠ 0 := by
        intro hz
        simp [hz] at hmid
      simp only [List.wrapFlat]
      have hr : List.wrapFlat u tout i < u.prod :=
        wrapFlat_lt u tout (List.Forall₂.length_eq hmo) hmt i
      have hdiv :
        (i / tout.prod % k % m * u.prod + List.wrapFlat u tout i) / u.prod =
          i / tout.prod % k % m := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero hmt),
          Nat.div_eq_of_lt hr, zero_add]
      have hmod' :
        (i / tout.prod % k % m * u.prod + List.wrapFlat u tout i) % u.prod =
          List.wrapFlat u tout i := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      rw [hdiv, Nat.mod_mod, Nat.mod_mod_of_dvd (i / tout.prod % k) hnm]
      have hlen_sm : s.length = u.length := List.Forall₂.length_eq ‹_›
      rw [WrapFlat.eq.WrapFlatMod.of.EqLengthS s u hlen_sm, hmod', ih (o := tout) i hmo hmt]


-- created on 2026-10-07
-- updated on 2026-12-29
