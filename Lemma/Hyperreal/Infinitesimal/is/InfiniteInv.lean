import Lemma.Hyperreal.Infinite.is.All_GtAbs
import Lemma.Hyperreal.Infinitesimal.is.All_LtAbs
import Lemma.Nat.Gt.of.Gt.Gt
import Lemma.Rat.GtInv_0.is.Gt_0
import Lemma.Rat.LtInvS.is.Gt.of.Gt_0.Gt_0
open Hyperreal Nat Rat


/--
attribute generated:
- [path](?lemma=Hyperreal.Infinitesimal.is.InfiniteInv)
- [comm](?lemma=Hyperreal.Infinitesimal.is.InfiniteInv)
- [mp](?lemma=Hyperreal.Infinitesimal.is.InfiniteInv)
- [mpr 1](?lemma=Hyperreal.Infinitesimal.is.InfiniteInv)
- [mp.mt](?lemma=Hyperreal.Infinitesimal.is.InfiniteInv)
- [mpr.mt 1](?lemma=Hyperreal.Infinitesimal.is.InfiniteInv)
-/
@[path, comm, mp, mpr 1, mp.mt, mpr.mt 1]
private lemma main
  [NeZero (x : ℝ*)] :
-- imply
  x → 0 ↔ x⁻¹ → ∞ := by
-- proof
  constructor <;>
    intro h
  .
    rw [Infinitesimal.is.All_LtAbs] at h
    rw [Infinite.is.All_GtAbs]
    intro ⟨δ, hδ⟩
    have hδ' := GtInv_0.of.Gt_0 hδ
    have h := h ⟨δ⁻¹, hδ'⟩
    simp at ⊢ h
    apply Gt.of.LtInvS.Gt_0.Gt_0
    .
      have := NeZero.ne x
      simpa
    .
      simpa
    .
      simpa
  .
    rw [Infinite.is.All_GtAbs] at h
    rw [Infinitesimal.is.All_LtAbs]
    intro ⟨δ, hδ⟩
    have hδ' := GtInv_0.of.Gt_0 hδ
    have h := h ⟨δ⁻¹, hδ'⟩
    simp at ⊢ h
    apply Gt.of.LtInvS.Gt_0.Gt_0
    .
      simpa
    .
      apply Gt_0.of.GtInv_0
      apply Gt.of.Gt.Gt h
      simpa
    .
      simpa


 -- created on 2025-12-11
 -- updated on 2026-12-09
