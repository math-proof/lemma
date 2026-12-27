module
import all Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part6
import all Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part30
import all Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part31
import all Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part33
import all Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part34
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.GroupTheory.Perm.Fin
public import Def.Combinatorics.Enumerative.Stirling.Part4
public import Lemma.Finset.Enumerative.Stirling
public import Def.Combinatorics.Enumerative.ZagierCyclicPermutationProduct.Part34


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/ZagierCyclicPermutationProduct.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# Products of two cyclic permutations

This file proves Zagier's formula for the cycle-count distribution of the product of two
cyclic permutations. It also identifies unsigned Stirling numbers of the first kind with
permutations having a prescribed number of cycles, counting fixed points as cycles.
-/
namespace MetaMathlibExt

theorem zagHorizontal_reverseOrder {n : ℕ} (hn : 0 < n)
    (e : Equiv.Perm (Fin n)) :
    zagHorizontal (zagReverseOrder hn e) = (zagHorizontal e)⁻¹ := by
  let R := zagReverseIndex n hn
  calc
    zagHorizontal (zagReverseOrder hn e) =
        e * (R * finRotate n * R⁻¹) * e⁻¹ := by
      simp only [zagHorizontal, zagReverseOrder, R, mul_inv_rev]
      group
    _ = e * (finRotate n)⁻¹ * e⁻¹ := by
      rw [zagReverseIndex_conj_finRotate]
    _ = (zagHorizontal e)⁻¹ := by
      simp only [zagHorizontal, mul_inv_rev]
      group

theorem zagReverseOrder_basePoint {n : ℕ} (hn : 0 < n)
    (e : Equiv.Perm (Fin n))
    (he : e (zagBasePoint ⟨0, hn⟩) = zagBasePoint ⟨0, hn⟩) :
    zagReverseOrder hn e (zagBasePoint ⟨0, hn⟩) =
      zagBasePoint ⟨0, hn⟩ := by
  rw [zagReverseOrder, Equiv.Perm.mul_apply, zagReverseIndex_apply]
  have hneg : -(zagBasePoint ⟨0, hn⟩) = zagBasePoint ⟨0, hn⟩ := by
    let hNeZero : NeZero n := ⟨hn.ne'⟩
    apply Fin.ext
    simp [zagBasePoint]
  rw [hneg, he]

theorem zagReverseOrder_symm_apply {n : ℕ} (hn : 0 < n)
    (e : Equiv.Perm (Fin n)) (x : Fin n) :
    (zagReverseOrder hn e).symm x = -(e.symm x) := by
  apply (zagReverseOrder hn e).injective
  rw [Equiv.apply_symm_apply, zagReverseOrder, Equiv.Perm.mul_apply,
    zagReverseIndex_apply, neg_neg, e.apply_symm_apply]

private theorem zagReverseIndex_lt {n : ℕ} (hn : 0 < n)
  (a b : Fin n) :
  -(finRotate n a) < -b ↔ ¬a < b ∧ b.val ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases m with
  | zero =>
    have ha : a = ⟨0, by omega⟩ := Subsingleton.elim _ _
    have hb : b = ⟨0, by omega⟩ := Subsingleton.elim _ _
    subst a
    subst b
    simp
  | succ m =>
    let hNeZero : NeZero (m + 2) := ⟨by omega⟩
    simp only [Fin.lt_def, Fin.val_neg', finRotate_apply,
      Fin.val_add, Fin.val_one]
    change ((m + 2) - (a.val + 1) % (m + 2)) % (m + 2) <
      ((m + 2) - b.val) % (m + 2) ↔
      ¬a.val < b.val ∧ b.val ≠ 0
    by_cases ha : a.val + 1 = m + 2
    · rw [ha, Nat.mod_self]
      simp only [Nat.sub_zero, Nat.mod_self, zero_lt_iff]
      by_cases hb : b.val = 0
      · simp [hb]
      · have hbpos : 0 < b.val := Nat.pos_of_ne_zero hb
        have hsubpos : 0 < (m + 2) - b.val := by omega
        have hsublt : (m + 2) - b.val < m + 2 := by omega
        rw [Nat.mod_eq_of_lt hsublt]
        constructor
        · intro _hleft
          exact ⟨by omega, hb⟩
        · intro _hright
          exact hsubpos.ne'
    · have halt : a.val + 1 < m + 2 := by omega
      rw [Nat.mod_eq_of_lt halt]
      have hleftlt : (m + 2) - (a.val + 1) < m + 2 := by omega
      rw [Nat.mod_eq_of_lt hleftlt]
      by_cases hb : b.val = 0
      · simp [hb, Nat.mod_self]
      · have hsublt : (m + 2) - b.val < m + 2 := by omega
        rw [Nat.mod_eq_of_lt hsublt]
        constructor
        · intro h
          exact ⟨by omega, hb⟩
        · rintro ⟨hab, -⟩
          omega

theorem zagReflected_exceedance_iff {n : ℕ} (hn : 0 < n)
    (e π : Equiv.Perm (Fin n)) (x : Fin n) :
    zagExceedance (zagReverseOrder hn e) (zagDiagonal e π)⁻¹
        (zagHorizontal e x) ↔
      ¬zagExceedance e π x ∧
        π x ≠ e (zagBasePoint x) := by
  have hreflect : (zagDiagonal e π)⁻¹ (zagHorizontal e x) = π x := by
    simp [zagDiagonal]
  have horder : e.symm (zagHorizontal e x) = finRotate n (e.symm x) := by
    simp [zagHorizontal, Equiv.Perm.mul_apply]
  rw [zagExceedance, zagReverseOrder_symm_apply,
    hreflect,
    zagReverseOrder_symm_apply, horder,
    zagReverseIndex_lt hn]
  constructor
  · rintro ⟨hexc, hzero⟩
    exact ⟨hexc, fun h => hzero (by
      rw [h, e.symm_apply_apply]
      rfl)⟩
  · rintro ⟨hexc, hbase⟩
    refine ⟨hexc, fun hzero => hbase ?_⟩
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact Fin.ext hzero

theorem zagCard_reflected_exceedances {n : ℕ} (hn : 0 < n)
    (e π : Equiv.Perm (Fin n)) :
    Nat.card {x : Fin n //
        zagExceedance (zagReverseOrder hn e) (zagDiagonal e π)⁻¹ x} =
      n - Nat.card {x : Fin n // zagExceedance e π x} - 1 := by
  classical
  let s := zagHorizontal e
  let base := e (zagBasePoint ⟨0, hn⟩)
  let reflected :
      {x : Fin n // ¬zagExceedance e π x ∧ π x ≠ base} ≃
        {x : Fin n //
          zagExceedance (zagReverseOrder hn e) (zagDiagonal e π)⁻¹ x} :=
    Equiv.subtypeEquiv s (fun x => by
      simpa only [s, base, show zagBasePoint x = zagBasePoint ⟨0, hn⟩ from
        Fin.ext rfl] using (zagReflected_exceedance_iff hn e π x).symm)
  let split :
      {x : Fin n // ¬zagExceedance e π x ∧ π x ≠ base} ≃
        {x : {x : Fin n // ¬zagExceedance e π x} // π x.1 ≠ base} := {
    toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
    left_inv := fun x => rfl
    right_inv := fun x => rfl
  }
  have hspecial : Fintype.card
      {x : {x : Fin n // ¬zagExceedance e π x} // π x.1 = base} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    let x₀ : Fin n := π.symm base
    have hx₀ : ¬zagExceedance e π x₀ := by
      intro hx
      have hright : e.symm (π x₀) = zagBasePoint ⟨0, hn⟩ := by
        change e.symm (π (π.symm base)) = zagBasePoint ⟨0, hn⟩
        rw [π.apply_symm_apply]
        change e.symm (e (zagBasePoint ⟨0, hn⟩)) = zagBasePoint ⟨0, hn⟩
        rw [e.symm_apply_apply]
      rw [zagExceedance, hright, Fin.lt_def] at hx
      exact Nat.not_lt_zero _ hx
    let q₀ : {x : {x : Fin n // ¬zagExceedance e π x} // π x.1 = base} :=
      ⟨⟨x₀, hx₀⟩, π.apply_symm_apply base⟩
    refine ⟨q₀, fun q => ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply π.injective
    exact q.2.trans q₀.2.symm
  have hanti : Fintype.card {x : Fin n // ¬zagExceedance e π x} =
      n - Fintype.card {x : Fin n // zagExceedance e π x} := by
    simpa only [Fintype.card_fin] using
      Fintype.card_subtype_compl (fun x : Fin n => zagExceedance e π x)
  rw [Nat.card_congr reflected.symm, Nat.card_congr split,
    Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    hspecial, hanti, Nat.card_eq_fintype_card]

theorem zagCycleQuotientCount_inv {n : ℕ}
    (f : Equiv.Perm (Fin n)) :
    cycleQuotientCount f⁻¹ = cycleQuotientCount f := by
  rw [cycleQuotientCount_eq, cycleQuotientCount_eq,
    Equiv.Perm.card_fixedPoints, Equiv.Perm.card_fixedPoints,
    Equiv.Perm.cycleType_inv]

end MetaMathlibExt
