import Lemma.Hyperreal.Infinitesimal.of.InfinitesimalMul.NotInfinitesimal
import Lemma.Hyperreal.InfinitesimalMul.of.Infinitesimal.Infinitesimal
open Hyperreal Nat


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinitesimal.is.InfinitesimalPow)
- [comm](?lemma=Hyperreal.InfinitesimalPow.is.Infinitesimal)
- [mp](?lemma=Hyperreal.InfinitesimalPow.of.Infinitesimal)
- [mpr](?lemma=Hyperreal.Infinitesimal.of.InfinitesimalPow)
-/
@[path, comm, mp, mpr]
private lemma main
  [NeZero (n : ℕ)]
-- given
  (x : ℝ*) :
-- imply
  x → 0 ↔ (x ^ n) → 0 := by
-- proof
  have h_n := NeZero.ne n
  constructor <;>
    intro h
  .
    induction n with
    | zero =>
      contradiction
    | succ n ih =>
      if h_n : n = 0 then
        subst h_n
        simpa
      else
        have ih := ih h_n
        have := InfinitesimalMul.of.Infinitesimal.Infinitesimal h ih
        rw [pow_succ]
        rwa [mul_comm]
  .
    induction n with
    | zero =>
      contradiction
    | succ n ih =>
      if h_n : n = 0 then
        subst h_n
        simp at h
        assumption
      else
        rw [pow_succ] at h
        by_contra h_x
        rw [mul_comm] at h
        have h := Infinitesimal.of.InfinitesimalMul.NotInfinitesimal h_x h
        have ih := ih h_n h
        have := InfinitesimalMul.of.Infinitesimal.Infinitesimal h ih
        grind


-- created on 2025-12-11
-- updated on 2026-12-04
