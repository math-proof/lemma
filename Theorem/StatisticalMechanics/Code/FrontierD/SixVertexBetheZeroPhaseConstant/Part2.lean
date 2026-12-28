module
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheScattering.Part2
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheSymmetricProduct
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheWordAlgebra.Part2
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheZeroPhaseCancellation
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheZeroPhaseConstant
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheZeroPhasePerturbation
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexCoordinateBethe.Part2
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexBetheZeroPhaseCancellation.Part2
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexBetheZeroPhaseConstant
open Finset Filter Topology


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexBetheZeroPhaseConstant.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

noncomputable section

theorem sixVertexBethePerturbedMProduct_eq
    {n : Nat} (c : Real) (p : Fin (n + 1) → Real)
    (ell : Fin (n + 1)) (eps : Real) :
    (∏ j, sixVertexBetheM c (sixVertexBethePhase
      (sixVertexBethePerturbRoot p ell eps j))) =
      sixVertexBetheM c (sixVertexBethePhase eps) *
        ∏ j ∈ (Finset.univ.erase ell),
          sixVertexBetheM c (sixVertexBethePhase (p j)) := by
  rw [← Finset.prod_erase_mul Finset.univ
    (fun j => sixVertexBetheM c (sixVertexBethePhase
      (sixVertexBethePerturbRoot p ell eps j))) (Finset.mem_univ ell)]
  rw [sixVertexBethePerturbRoot_same]
  have herase :
      (∏ j ∈ (Finset.univ.erase ell), sixVertexBetheM c
        (sixVertexBethePhase (sixVertexBethePerturbRoot p ell eps j))) =
      ∏ j ∈ (Finset.univ.erase ell),
        sixVertexBetheM c (sixVertexBethePhase (p j)) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [sixVertexBethePerturbRoot_ne p ell j (Finset.mem_erase.mp hj).1]
  rw [herase]
  ring

theorem sixVertexBethePerturbedLProduct_eq
    {n : Nat} (c : Real) (p : Fin (n + 1) → Real)
    (ell : Fin (n + 1)) (eps : Real) :
    (∏ j, sixVertexBetheL c (sixVertexBethePhase
      (sixVertexBethePerturbRoot p ell eps j))) =
      sixVertexBetheL c (sixVertexBethePhase eps) *
        ∏ j ∈ (Finset.univ.erase ell),
          sixVertexBetheL c (sixVertexBethePhase (p j)) := by
  rw [← Finset.prod_erase_mul Finset.univ
    (fun j => sixVertexBetheL c (sixVertexBethePhase
      (sixVertexBethePerturbRoot p ell eps j))) (Finset.mem_univ ell)]
  rw [sixVertexBethePerturbRoot_same]
  have herase :
      (∏ j ∈ (Finset.univ.erase ell), sixVertexBetheL c
        (sixVertexBethePhase (sixVertexBethePerturbRoot p ell eps j))) =
      ∏ j ∈ (Finset.univ.erase ell),
        sixVertexBetheL c (sixVertexBethePhase (p j)) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [sixVertexBethePerturbRoot_ne p ell j (Finset.mem_erase.mp hj).1]
  rw [herase]
  ring

theorem sixVertexBethePerturbedBoundaryRatio_sum
    {n : Nat} {N : Nat} (p : Fin (n + 1) → Real)
    (ell : Fin (n + 1)) (hell : p ell = 0) (eps : Real)
    (F : Equiv.Perm (Fin (n + 1)) → Complex) :
    (∑ sigma,
      (sixVertexBethePhase (p (sigma (Fin.last n))) /
        sixVertexBethePhase (sixVertexBethePerturbRoot p ell eps
          (sigma (Fin.last n)))) ^ N * F sigma) =
      (∑ sigma, F sigma) +
        (sixVertexBethePhase eps ^ (-(N : Int)) - 1) *
          ∑ sigma with sigma (Fin.last n) = ell, F sigma := by
  calc
    _ = ∑ sigma, (F sigma +
        (sixVertexBethePhase eps ^ (-(N : Int)) - 1) *
          (if sigma (Fin.last n) = ell then F sigma else 0)) := by
      apply Finset.sum_congr rfl
      intro sigma hsigma
      by_cases hslot : sigma (Fin.last n) = ell
      · rw [if_pos hslot, hslot, hell]
        simp only [sixVertexBethePerturbRoot_same, sixVertexBethePhase,
          Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_div, one_pow]
        rw [zpow_neg, inv_pow, zpow_natCast]
        ring
      · rw [if_neg hslot,
          sixVertexBethePerturbRoot_ne p ell _ hslot]
        have hz : sixVertexBethePhase (p (sigma (Fin.last n))) ≠ 0 :=
          Complex.exp_ne_zero _
        rw [div_self hz, one_pow, one_mul]
        ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2
      rw [← Finset.sum_filter]


theorem SixVertexSatisfiesMultiplicativeBetheEquations.perturbedConstantWordTotal_eq
    {c : Real} (hc : 2 < c) {N n : Nat} (p : Fin (n + 1) → Real)
    (hp : SixVertexSatisfiesMultiplicativeBetheEquations c N (n + 1) p)
    (ell : Fin (n + 1)) (hell : p ell = 0)
    (hother : ∀ j, j ≠ ell → sixVertexBethePhase (p j) ≠ 1)
    (x : Fin (n + 1) → Int) (eps : Real) :
    sixVertexBethePerturbedConstantWordTotal N c p ell x eps =
      (∏ j ∈ (Finset.univ.erase ell),
        sixVertexBetheM c (sixVertexBethePhase (p j))) *
      ((sixVertexBetheM c (sixVertexBethePhase eps) +
          sixVertexBetheL c (sixVertexBethePhase eps)) *
        (∑ sigma, sixVertexBetheAmplitude c p sigma *
          sixVertexBetheIntMonomial (sixVertexBethePerturbRoot p ell eps)
            sigma x) +
        sixVertexBetheL c (sixVertexBethePhase eps) *
          (sixVertexBethePhase eps ^ (-(N : Int)) - 1) *
          ∑ sigma with sigma (Fin.last n) = ell,
            sixVertexBetheAmplitude c p sigma *
              sixVertexBetheIntMonomial
                (sixVertexBethePerturbRoot p ell eps) sigma x) := by
  let q := sixVertexBethePerturbRoot p ell eps
  let MP := ∏ j ∈ (Finset.univ.erase ell),
    sixVertexBetheM c (sixVertexBethePhase (p j))
  let W : Equiv.Perm (Fin (n + 1)) → Complex := fun sigma =>
    sixVertexBetheAmplitude c p sigma *
      sixVertexBetheIntMonomial q sigma x
  unfold sixVertexBethePerturbedConstantWordTotal
    sixVertexBethePerturbedWordTerm
  simp only [sixVertexBetheWordCoefficient_empty,
    sixVertexBetheWordCoefficient_univ,
    sixVertexBetheWordMonomial_empty,
    sixVertexBetheWordMonomial_univ]
  have hM (sigma : Equiv.Perm (Fin (n + 1))) :
      (∏ i, sixVertexBetheM c (sixVertexBethePhase (q (sigma i)))) =
        sixVertexBetheM c (sixVertexBethePhase eps) * MP := by
    calc
      _ = ∏ i, sixVertexBetheM c (sixVertexBethePhase (q i)) :=
        Equiv.prod_comp sigma _
      _ = _ := by
        simpa only [q, MP] using
          sixVertexBethePerturbedMProduct_eq c p ell eps
  have hL (sigma : Equiv.Perm (Fin (n + 1))) :
      (∏ i, sixVertexBetheL c (sixVertexBethePhase (q (sigma i)))) =
        sixVertexBetheL c (sixVertexBethePhase eps) * MP := by
    calc
      _ = ∏ i, sixVertexBetheL c (sixVertexBethePhase (q i)) :=
        Equiv.prod_comp sigma _
      _ = sixVertexBetheL c (sixVertexBethePhase eps) *
          ∏ j ∈ (Finset.univ.erase ell),
            sixVertexBetheL c (sixVertexBethePhase (p j)) := by
          simpa only [q] using sixVertexBethePerturbedLProduct_eq c p ell eps
      _ = _ := by
        rw [hp.puncturedLProduct_eq_MProduct hc p ell hell hother]
  change (∑ sigma, (
      sixVertexBetheAmplitude c p sigma *
          (∏ i, sixVertexBetheM c (sixVertexBethePhase (q (sigma i)))) *
            sixVertexBetheIntMonomial q sigma x +
      sixVertexBetheAmplitude c p sigma *
          (∏ i, sixVertexBetheL c (sixVertexBethePhase (q (sigma i)))) *
            sixVertexBetheIntMonomial q sigma
              (sixVertexBetheShiftCoordinates N x))) = _
  simp_rw [hM, hL]
  rw [Finset.sum_add_distrib]
  have hfirst :
      (∑ sigma, sixVertexBetheAmplitude c p sigma *
          (sixVertexBetheM c (sixVertexBethePhase eps) * MP) *
          sixVertexBetheIntMonomial q sigma x) =
        (sixVertexBetheM c (sixVertexBethePhase eps) * MP) *
          ∑ sigma, sixVertexBetheAmplitude c p sigma *
            sixVertexBetheIntMonomial q sigma x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro sigma hsigma
    ring
  have hsecond :
      (∑ sigma, sixVertexBetheAmplitude c p sigma *
          (sixVertexBetheL c (sixVertexBethePhase eps) * MP) *
          sixVertexBetheIntMonomial q sigma
            (sixVertexBetheShiftCoordinates N x)) =
        (sixVertexBetheL c (sixVertexBethePhase eps) * MP) *
          ∑ sigma, sixVertexBetheAmplitude c p sigma *
            sixVertexBetheIntMonomial q sigma
              (sixVertexBetheShiftCoordinates N x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro sigma hsigma
    ring
  rw [hfirst, hsecond]
  have hshift := hp.perturbedMonomial_shift_sum hc p ell eps x
  rw [hshift]
  let B : Equiv.Perm (Fin (n + 1)) → Complex := fun sigma =>
    sixVertexBetheAmplitude c p sigma * sixVertexBetheIntMonomial q sigma x
  have hratio := sixVertexBethePerturbedBoundaryRatio_sum
    (N := N) p ell hell eps B
  dsimp only [B] at hratio
  have hratio' :
      (∑ sigma,
        (sixVertexBethePhase (p (sigma (Fin.last n))) /
          sixVertexBethePhase (sixVertexBethePerturbRoot p ell eps
            (sigma (Fin.last n)))) ^ N *
          sixVertexBetheAmplitude c p sigma *
          sixVertexBetheIntMonomial q sigma x) =
        (∑ sigma, sixVertexBetheAmplitude c p sigma *
          sixVertexBetheIntMonomial q sigma x) +
        (sixVertexBethePhase eps ^ (-(N : Int)) - 1) *
          ∑ sigma with sigma (Fin.last n) = ell,
            sixVertexBetheAmplitude c p sigma *
              sixVertexBetheIntMonomial q sigma x := by
    calc
      _ = ∑ sigma,
          (sixVertexBethePhase (p (sigma (Fin.last n))) /
            sixVertexBethePhase (sixVertexBethePerturbRoot p ell eps
              (sigma (Fin.last n)))) ^ N *
            (sixVertexBetheAmplitude c p sigma *
              sixVertexBetheIntMonomial q sigma x) := by
                apply Finset.sum_congr rfl
                intro sigma hsigma
                ring
      _ = _ := hratio
  rw [hratio']
  dsimp only [MP, W, q]
  ring

theorem continuous_sixVertexBethePerturbedIntMonomial
    {n : Nat} (p : Fin n → Real) (ell : Fin n)
    (sigma : Equiv.Perm (Fin n)) (x : Fin n → Int) :
    Continuous (fun eps : Real =>
      sixVertexBetheIntMonomial (sixVertexBethePerturbRoot p ell eps)
        sigma x) := by
  unfold sixVertexBetheIntMonomial
  apply continuous_finsetProd
  intro i hi
  let f : Real → Complex := fun eps => sixVertexBethePhase
    (sixVertexBethePerturbRoot p ell eps (sigma i))
  have hf : Continuous f := by
    unfold f sixVertexBethePhase
    exact Complex.continuous_exp.comp
      (continuous_const.mul
        (Complex.continuous_ofReal.comp ((continuous_apply (sigma i)).comp
          (continuous_sixVertexBethePerturbRoot p ell))))
  exact hf.zpow₀ (x i) (fun eps => Or.inl (Complex.exp_ne_zero _))

theorem sixVertexBetheL_phase_mul_zpow_neg_sub_one_tendsto
    (c : Real) (N : Nat) :
    Tendsto (fun eps : Real =>
      sixVertexBetheL c (sixVertexBethePhase eps) *
        (sixVertexBethePhase eps ^ (-(N : Int)) - 1))
      (nhdsWithin (0 : Real) (Set.singleton (0 : Real))ᶜ)
      (nhds ((c : Complex) ^ 2 * N)) := by
  have hzpow : Tendsto (fun eps : Real =>
      sixVertexBethePhase eps ^ (-(N : Int)))
      (nhdsWithin (0 : Real) (Set.singleton (0 : Real))ᶜ)
      (nhds (1 : Complex)) := by
    have hcont : Continuous (fun eps : Real =>
        sixVertexBethePhase eps ^ (-(N : Int))) := by
      unfold sixVertexBethePhase
      apply Continuous.zpow₀
      · fun_prop
      · exact fun eps => Or.inl (Complex.exp_ne_zero _)
    have h := hcont.continuousAt.mono_left
      (inf_le_left : nhdsWithin (0 : Real) (Set.singleton (0 : Real))ᶜ ≤
        nhds (0 : Real))
    simpa [sixVertexBethePhase] using! h
  have hprod := (sixVertexBetheL_phase_mul_one_sub_pow_tendsto c N).mul hzpow
  have hprod' : Tendsto (fun eps : Real =>
      sixVertexBetheL c (sixVertexBethePhase eps) *
        (1 - sixVertexBethePhase eps ^ N) *
        sixVertexBethePhase eps ^ (-(N : Int)))
      (nhdsWithin (0 : Real) (Set.singleton (0 : Real))ᶜ)
      (nhds ((c : Complex) ^ 2 * N)) := by
    simpa using hprod
  apply hprod'.congr'
  filter_upwards [] with eps
  have hz : sixVertexBethePhase eps ≠ 0 := Complex.exp_ne_zero _
  rw [zpow_neg, zpow_natCast]
  field_simp [pow_ne_zero N hz]

theorem continuous_sixVertexBethePerturbedWaveSum
    {n : Nat} (c : Real) (p : Fin n → Real) (ell : Fin n)
    (x : Fin n → Int) :
    Continuous (fun eps : Real =>
      ∑ sigma : Equiv.Perm (Fin n), sixVertexBetheAmplitude c p sigma *
        sixVertexBetheIntMonomial (sixVertexBethePerturbRoot p ell eps)
          sigma x) := by
  apply continuous_finsetSum
  intro sigma hsigma
  exact continuous_const.mul
    (continuous_sixVertexBethePerturbedIntMonomial p ell sigma x)

theorem continuous_sixVertexBethePerturbedBoundarySum
    {n : Nat} (c : Real) (p : Fin (n + 1) → Real)
    (ell : Fin (n + 1)) (x : Fin (n + 1) → Int) :
    Continuous (fun eps : Real =>
      ∑ sigma : Equiv.Perm (Fin (n + 1)) with sigma (Fin.last n) = ell,
        sixVertexBetheAmplitude c p sigma *
          sixVertexBetheIntMonomial (sixVertexBethePerturbRoot p ell eps)
            sigma x) := by
  apply continuous_finsetSum
  intro sigma hsigma
  exact continuous_const.mul
    (continuous_sixVertexBethePerturbedIntMonomial p ell sigma x)


theorem SixVertexSatisfiesMultiplicativeBetheEquations.perturbedConstantWordTotal_tendsto
    {c : Real} (hc : 2 < c) {N n : Nat} (p : Fin (n + 1) → Real)
    (hp : SixVertexSatisfiesMultiplicativeBetheEquations c N (n + 1) p)
    (ell : Fin (n + 1)) (hell : p ell = 0)
    (hother : ∀ j, j ≠ ell → sixVertexBethePhase (p j) ≠ 1)
    (x : Fin (n + 1) → Int) :
    Tendsto (sixVertexBethePerturbedConstantWordTotal N c p ell x)
      (nhdsWithin (0 : Real) (Set.singleton (0 : Real))ᶜ)
      (nhds (
        ((2 : Complex) - (c : Complex) ^ 2) *
          (∏ j ∈ (Finset.univ.erase ell),
            sixVertexBetheM c (sixVertexBethePhase (p j))) *
          sixVertexCoordinateBetheIntWave c p x +
        (c : Complex) ^ 2 * N *
          (∏ j ∈ (Finset.univ.erase ell),
            sixVertexBetheM c (sixVertexBethePhase (p j))) *
          ∑ sigma with sigma (Fin.last n) = ell,
            sixVertexBetheAmplitude c p sigma *
              sixVertexBetheIntMonomial p sigma x)) := by
  let MP : Complex := ∏ j ∈ (Finset.univ.erase ell),
    sixVertexBetheM c (sixVertexBethePhase (p j))
  let W : Real → Complex := fun eps =>
    ∑ sigma, sixVertexBetheAmplitude c p sigma *
      sixVertexBetheIntMonomial (sixVertexBethePerturbRoot p ell eps) sigma x
  let B : Real → Complex := fun eps =>
    ∑ sigma with sigma (Fin.last n) = ell,
      sixVertexBetheAmplitude c p sigma *
        sixVertexBetheIntMonomial (sixVertexBethePerturbRoot p ell eps) sigma x
  have hW : Tendsto W
      (nhdsWithin (0 : Real) (Set.singleton (0 : Real))ᶜ)
      (nhds (sixVertexCoordinateBetheIntWave c p x)) := by
    have h := (continuous_sixVertexBethePerturbedWaveSum c p ell x).continuousAt
      |>.mono_left (inf_le_left : nhdsWithin (0 : Real)
        (Set.singleton (0 : Real))ᶜ ≤ nhds (0 : Real))
    change Tendsto W (nhdsWithin (0 : Real)
      (Set.singleton (0 : Real))ᶜ) (nhds (W 0)) at h
    have hzero : W 0 = sixVertexCoordinateBetheIntWave c p x := by
      dsimp [W]
      rw [sixVertexBethePerturbRoot_zero p ell hell]
      rfl
    rwa [hzero] at h
  have hB : Tendsto B
      (nhdsWithin (0 : Real) (Set.singleton (0 : Real))ᶜ)
      (nhds (∑ sigma with sigma (Fin.last n) = ell,
        sixVertexBetheAmplitude c p sigma *
          sixVertexBetheIntMonomial p sigma x)) := by
    have h := (continuous_sixVertexBethePerturbedBoundarySum c p ell x).continuousAt
      |>.mono_left (inf_le_left : nhdsWithin (0 : Real)
        (Set.singleton (0 : Real))ᶜ ≤ nhds (0 : Real))
    change Tendsto B (nhdsWithin (0 : Real)
      (Set.singleton (0 : Real))ᶜ) (nhds (B 0)) at h
    have hzero : B 0 = ∑ sigma with sigma (Fin.last n) = ell,
        sixVertexBetheAmplitude c p sigma *
          sixVertexBetheIntMonomial p sigma x := by
      dsimp [B]
      rw [sixVertexBethePerturbRoot_zero p ell hell]
    rwa [hzero] at h
  have hG := sixVertexBetheL_phase_mul_zpow_neg_sub_one_tendsto c N
  have hnormal : Tendsto (fun eps : Real => MP *
      (((2 : Complex) - (c : Complex) ^ 2) * W eps +
        (sixVertexBetheL c (sixVertexBethePhase eps) *
          (sixVertexBethePhase eps ^ (-(N : Int)) - 1)) * B eps))
      (nhdsWithin (0 : Real) (Set.singleton (0 : Real))ᶜ)
      (nhds (((2 : Complex) - (c : Complex) ^ 2) * MP *
        sixVertexCoordinateBetheIntWave c p x +
        (c : Complex) ^ 2 * N * MP *
          ∑ sigma with sigma (Fin.last n) = ell,
            sixVertexBetheAmplitude c p sigma *
              sixVertexBetheIntMonomial p sigma x)) := by
    convert tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul hW).add (hG.mul hB)) using 1 <;> ring
  apply hnormal.congr'
  have hne : ∀ᶠ eps in nhdsWithin (0 : Real)
      (Set.singleton (0 : Real))ᶜ, eps ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with eps heps
    exact heps
  have hinter : ∀ᶠ eps in nhdsWithin (0 : Real)
      (Set.singleton (0 : Real))ᶜ, eps ∈ Set.Ioo (-Real.pi) Real.pi :=
    mem_inf_of_left (Ioo_mem_nhds
      (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)
  filter_upwards [hne, hinter] with eps hneps heps
  rw [hp.perturbedConstantWordTotal_eq hc p ell hell hother x eps]
  have hadd := sixVertexBetheL_add_M (c := c)
    (sixVertexBethePhase_ne_one_of_mem_Ioo_of_ne_zero heps hneps)
  rw [show sixVertexBetheM c (sixVertexBethePhase eps) +
      sixVertexBetheL c (sixVertexBethePhase eps) =
      (2 : Complex) - (c : Complex) ^ 2 by
        rw [add_comm]
        exact hadd]

end
end StatMech.FrontierD
