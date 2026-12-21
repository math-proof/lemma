module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Lemma.Fin.InvolutiveRothFlip
public import Lemma.Vector.RothCentered_RothFlip.eq.NegRothCentered.RothBox.All_Lt0
public import Lemma.Vector.RothCentered_RothFlip.eq.RothCentered.RothBox.Ne
open MathlibExt.NumberTheory.RothAuxiliary
open Fin Vector
public section


@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
  {h k : Fin m}
-- given
  (hr : ∀ h, 0 < r h)
  (hhk : h ≠ k) :
-- imply
  ∑ j : RothBox r, rothCentered r j h * rothCentered r j k = 0 := by
-- proof
  let e : RothBox r ≃ RothBox r :=
    (InvolutiveRothFlip r h).toPerm (rothFlip r h)
  have hreindex := Equiv.sum_comp e
    (fun j : RothBox r ↦ rothCentered r j h * rothCentered r j k)
  have hkh : k ≠ h := Ne.symm hhk
  have hneg :
    (∑ j : RothBox r,
        rothCentered r (rothFlip r h j) h * rothCentered r (rothFlip r h j) k) =
      -(∑ j : RothBox r, rothCentered r j h * rothCentered r j k) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [RothCentered_RothFlip.eq.NegRothCentered.RothBox.All_Lt0 hr,
      RothCentered_RothFlip.eq.RothCentered.RothBox.Ne hkh]
    ring
  change
    (∑ j : RothBox r,
        rothCentered r (rothFlip r h j) h * rothCentered r (rothFlip r h j) k) =
      ∑ j : RothBox r, rothCentered r j h * rothCentered r j k at hreindex
  rw [hneg] at hreindex
  linarith


-- created on 2026-10-21
-- updated on 2026-11-29
