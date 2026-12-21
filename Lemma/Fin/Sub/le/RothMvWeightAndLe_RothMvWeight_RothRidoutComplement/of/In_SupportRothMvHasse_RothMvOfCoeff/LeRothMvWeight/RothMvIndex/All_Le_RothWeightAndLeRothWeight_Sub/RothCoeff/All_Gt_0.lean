module
public import Lemma.Fin.CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex
public import Lemma.Vector.RothDegreeBoundRothMvOfCoeff.RothCoeff
public import Lemma.Vector.EqCoeffRothMvOfCoeff_RothBoxIndex.RothBox.RothCoeff
public import Lemma.Vector.RothMvWeight_Add.eq.Add_RothMvWeight.RothMvIndex
public import Lemma.Vector.RothMvWeight_RothRidoutComplement.eq.Sub_RothMvWeight.All_Le_Get.All_Lt0Get
open MathlibExt.NumberTheory.RothAuxiliary Fin Vector


/--
[roth_ridout_hasse_support_weights](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {m : ℕ}
  {r : Fin m → ℕ}
  {c : RothCoeff r} {T θ : ℝ}
  {i k : RothMvIndex m}
-- given
  (hr : ∀ h : Fin m, r[h] > 0)
  (hbalanced : ∀ j, c j ≠ 0 →
    T ≤ rothWeight r (fun h ↦ j h) ∧
      rothWeight r (fun h ↦ j h) ≤ (m : ℝ) - T)
  (hk : k ∈ (rothMvHasse i (rothMvOfCoeff c)).support)
  (hi : rothMvWeight r i ≤ θ) :
-- imply
  T - θ ≤ rothMvWeight r k ∧
    T ≤ rothMvWeight r (rothRidoutComplement r k) := by
-- proof
  have hcoeff := MvPolynomial.mem_support_iff.mp hk
  rw [CoeffRothMvHasse.eq.MulProd_ChooseExtAddCoeffAdd.of.RothMvIndex] at hcoeff
  have hsource : (rothMvOfCoeff c).coeff (k + i) ≠ 0 := by
    intro hz
    exact hcoeff (by rw [hz, MulZeroClass.mul_zero])
  have hsourcemem : k + i ∈ (rothMvOfCoeff c).support :=
    MvPolynomial.mem_support_iff.mpr hsource
  have hkibound : ∀ h : Fin m, (k + i) h ≤ r[h] :=
    RothDegreeBoundRothMvOfCoeff.RothCoeff c (k + i) hsourcemem
  let j : RothBox r := fun h ↦
    ⟨(k + i) h, Nat.lt_succ_iff.mpr (hkibound h)⟩
  have hindex : rothBoxIndex j = k + i := by
    ext h
    simp [j, EqRothBoxIndex.RothBox]
  have hc : c j ≠ 0 := by
    rwa [← EqCoeffRothMvOfCoeff_RothBoxIndex.RothBox.RothCoeff c j, hindex]
  have hweight : rothWeight r (fun h ↦ j h) = rothMvWeight r (k + i) := by
    unfold rothWeight rothMvWeight
    apply Finset.sum_congr rfl
    intro h _
    simp [j]
  have hbal := hbalanced j hc
  rw [hweight, Vector.RothMvWeight_Add.eq.Add_RothMvWeight.RothMvIndex] at hbal
  have hkbound : ∀ h, k h ≤ r[h] := by
    intro h
    exact (Nat.le_add_right (k h) (i h)).trans (hkibound h)
  have hnonneg : 0 ≤ rothMvWeight r i := by
    unfold rothMvWeight
    positivity
  constructor
  ·
    linarith [hi]
  ·
    rw [Vector.RothMvWeight_RothRidoutComplement.eq.Sub_RothMvWeight.All_Le_Get.All_Lt0Get hr hkbound]
    linarith


-- created on 2026-10-21
-- updated on 2026-12-20
