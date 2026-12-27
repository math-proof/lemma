module
public import Def.v1.Atlas.DifferentialAnalysis.code.SobolevEmbedding.Part5
public import Theorem.Real.Atlas.v1.DifferentialAnalysis.code.SobolevEmbedding
public import Theorem.Real.Atlas.v1.DifferentialAnalysis.code.WeightedSobolevSchwartz
public import Def.v1.Atlas.DifferentialAnalysis.code.WeightedSobolevSchwartz
public import Instance.v1.Atlas.DifferentialAnalysis.code.CompactSobolevEmbedding
public import Structure.SchwartzWeightedSobolev.MemAllWeightedSobolev.FunctionEuclideanSpaceRealFin_Complex.WeightedSobolevSpace.All_EqToFunS
public import Instance.CoeFun.MemAllWeightedSobolev
open MeasureTheory Filter Topology
open scoped ZeroAtInfty


@[expose] public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/CompactSobolevEmbedding.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

/-- Weighted Sobolev→`C^j`₀ step (Melrose Prop. 10.4): if `⟨x⟩^k · f` lies in
`SobolevSpace n k` for every `k`, then `⟨x⟩^l · f` is a `C^j` function vanishing
at infinity together with all derivatives of order `≤ j`. -/
def SobolevEmbedding.weightedSobolev_to_contDiffZeroAtInfty {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hf : ∀ k : ℕ, ∃ u : SobolevEmbedding.SobolevSpace n k,
      u.toFun = fun x => (↑(TestFunctions.japaneseBracket n x ^ k) : ℂ) * f x)
    (j l : ℕ) :
    { v : TestFunctions.ContDiffZeroAtInftyN n j //
      ∀ x, v.toZeroAtInftyContinuousMap x =
        (↑(TestFunctions.japaneseBracket n x ^ l) : ℂ) * f x } := by
  -- upstream gap: closure of C₀^j under inverse Japanese-bracket powers,
  -- needed to lower the Sobolev weight exponent from k to l.
  sorry

namespace SchwartzWeightedSobolev

/-- The iterated Fréchet derivatives (up to order `k`) of the `Cᵏ` witness of
a Schwartz test function lie in `L²` with respect to Lebesgue measure. -/
def allWeightedSobolevToSchwartz {n : ℕ}
    (w : MemAllWeightedSobolev n) :
    { u : TestFunctions.SchwartzTestFunctionSpace n // u.toFun = w.toFun } := by


  have hf : ∀ k : ℕ, ∃ u : SobolevEmbedding.SobolevSpace n k,
      u.toFun = fun x =>
        (↑(TestFunctions.japaneseBracket n x ^ k) : ℂ) * w.toFun x := by
    intro k
    refine ⟨(w.mem_weighted k).witness, ?_⟩
    funext x
    have hcons := w.consistent k x


    have hne : (↑(TestFunctions.japaneseBracket n x ^ k) : ℂ) ≠ 0 :=
      SobolevEmbedding.japaneseBracket_pow_ne_zero_complex x k
    simp only [WeightedSobolevSpace.toFun] at hcons
    field_simp at hcons ⊢
    exact hcons.symm

  refine ⟨⟨w.toFun, fun j l => ?_⟩, rfl⟩

  let ⟨v, hv⟩ := SobolevEmbedding.weightedSobolev_to_contDiffZeroAtInfty w.toFun hf j l
  refine ⟨⟨v⟩, fun x => ?_⟩

  change w.toFun x = (↑(TestFunctions.japaneseBracket n x ^ l) : ℂ)⁻¹ *
    v.toZeroAtInftyContinuousMap x
  have hv_x : v.toZeroAtInftyContinuousMap x =
    (↑(TestFunctions.japaneseBracket n x ^ l) : ℂ) * w.toFun x := hv x
  rw [hv_x]
  rw [inv_mul_cancel_left₀ (SobolevEmbedding.japaneseBracket_pow_ne_zero_complex x l)]

/-- Plain version of `allWeightedSobolevToSchwartz` discarding the proof of
the pointwise identity. -/
def allWeightedSobolevToSchwartz' {n : ℕ}
    (w : MemAllWeightedSobolev n) :
    TestFunctions.SchwartzTestFunctionSpace n :=
  (allWeightedSobolevToSchwartz w).val

/-- A function `f : ℝⁿ → ℂ` is Schwartz if it arises as the underlying
function of some element of `SchwartzTestFunctionSpace n`. -/
@[simp]

def IsSchwartz (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ u : TestFunctions.SchwartzTestFunctionSpace n, u.toFun = f

/-- A function `f : ℝⁿ → ℂ` lies in every weighted Sobolev space if it arises
as the underlying function of some `MemAllWeightedSobolev n`. -/
def IsInAllWeightedSobolev (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∃ w : MemAllWeightedSobolev n, w.toFun = f

end SchwartzWeightedSobolev
end
