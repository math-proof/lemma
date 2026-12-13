module
public import Initialize.Tactic.Attr.Basic
public import Syntax.LinearAlgebra.Matrix.Pow
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter4.Def_4_7
open Matrix Real


public abbrev IsSpikedCovariance.posSemidef
  {d : ℕ}
  {S : ℝ ^ [d, d]}
  {θ : ℝ}
  {v : EuclideanSpace ℝ (Fin d)}
-- given
  (h : IsSpikedCovariance S θ v) :
-- imply
  S.PosSemidef := by
-- proof
  obtain ⟨hθ, _, hS⟩ := h
  rw [hS]
  apply PosSemidef.add
  ·
    have : vecMulVec v.ofLp v.ofLp = vecMulVec v.ofLp (star v.ofLp) := by
      simp [star_trivial]
    rw [this]
    exact (posSemidef_vecMulVec_self_star v.ofLp).smul (le_of_lt hθ)
  · exact PosSemidef.one

public abbrev IsSpikedCovariance.isHermitian
  {d : ℕ}
  {S : ℝ ^ [d, d]}
  {θ : ℝ}
  {v : EuclideanSpace ℝ (Fin d)}
-- given
  (h : IsSpikedCovariance S θ v) :
-- imply
  S.IsHermitian :=
-- proof
  h.posSemidef.isHermitian

public abbrev dotProduct_self_eq_one_of_norm_eq_one
  {d : ℕ}
  {v : EuclideanSpace ℝ (Fin d)}
-- given
  (hv : ‖v‖ = 1) :
-- imply
  (v : Fin d → ℝ) ⬝ᵥ v = 1 := by
-- proof
  have h1 : @inner ℝ _ _ v v = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rwa [show (v : Fin d → ℝ) ⬝ᵥ v = @inner ℝ _ _ v v by simp [inner, dotProduct]]

public abbrev IsSpikedCovariance.mulVec_spike
  {d : ℕ}
  {S : ℝ ^ [d, d]}
  {θ : ℝ}
  {v : EuclideanSpace ℝ (Fin d)}
-- given
  (h : IsSpikedCovariance S θ v) :
-- imply
  S.mulVec v = (1 + θ) • v := by
-- proof
  obtain ⟨_, hv, hS⟩ := h
  rw [hS]
  simp only [add_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
  rw [dotProduct_self_eq_one_of_norm_eq_one hv]
  ext i
  simp [add_comm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

public abbrev principalAngle_nonneg
  {d : ℕ}
  {u v : EuclideanSpace ℝ (Fin d)} :
-- imply
  0 ≤ principalAngle u v :=
-- proof
  arccos_nonneg _

public abbrev principalAngle_le_pi
  {d : ℕ}
  {u v : EuclideanSpace ℝ (Fin d)} :
-- imply
  principalAngle u v ≤ π :=
-- proof
  arccos_le_pi _

public abbrev principalAngle_le_pi_div_two
  {d : ℕ}
  {u v : EuclideanSpace ℝ (Fin d)} :
-- imply
  principalAngle u v ≤ π / 2 := by
-- proof
  unfold principalAngle
  rw [show π / 2 = arccos 0 by simp [arccos_zero]]
  exact arccos_le_arccos (abs_nonneg _)

public abbrev principalAngle_comm
  {d : ℕ}
  {u v : EuclideanSpace ℝ (Fin d)} :
-- imply
  principalAngle u v = principalAngle v u := by
-- proof
  unfold principalAngle
  congr 1
  rw [abs_eq_abs]
  left
  exact (real_inner_comm u v).symm


/--
[IsSpikedCovariance.posSemidef](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Def_4_7.lean)
-/
@[path]
private lemma main
  {d : ℕ}
  {S : ℝ ^ [d, d]}
  {θ : ℝ}
  {v : EuclideanSpace ℝ (Fin d)}
-- given
  (h : IsSpikedCovariance S θ v) :
-- imply
  S.PosSemidef :=
-- proof
  h.posSemidef

/--
[IsSpikedCovariance.isHermitian](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Def_4_7.lean)
-/
@[path]
private lemma isHermitian_path
  {d : ℕ}
  {S : ℝ ^ [d, d]}
  {θ : ℝ}
  {v : EuclideanSpace ℝ (Fin d)}
-- given
  (h : IsSpikedCovariance S θ v) :
-- imply
  S.IsHermitian :=
-- proof
  h.isHermitian

/--
[dotProduct_self_eq_one_of_norm_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Def_4_7.lean)
-/
@[path]
private lemma dotProduct_self_eq_one_of_norm_eq_one_path
  {d : ℕ}
  {v : EuclideanSpace ℝ (Fin d)}
-- given
  (hv : ‖v‖ = 1) :
-- imply
  (v : Fin d → ℝ) ⬝ᵥ v = 1 :=
-- proof
  dotProduct_self_eq_one_of_norm_eq_one hv

/--
[IsSpikedCovariance.mulVec_spike](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Def_4_7.lean)
-/
@[path]
private lemma mulVec_spike_path
  {d : ℕ}
  {S : ℝ ^ [d, d]}
  {θ : ℝ}
  {v : EuclideanSpace ℝ (Fin d)}
-- given
  (h : IsSpikedCovariance S θ v) :
-- imply
  S.mulVec v = (1 + θ) • v :=
-- proof
  h.mulVec_spike

/--
[principalAngle_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Def_4_7.lean)
-/
@[path]
private lemma principalAngle_nonneg_path
  {d : ℕ}
  {u v : EuclideanSpace ℝ (Fin d)} :
-- imply
  0 ≤ principalAngle u v :=
-- proof
  principalAngle_nonneg

/--
[principalAngle_le_pi](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Def_4_7.lean)
-/
@[path]
private lemma principalAngle_le_pi_path
  {d : ℕ}
  {u v : EuclideanSpace ℝ (Fin d)} :
-- imply
  principalAngle u v ≤ π :=
-- proof
  principalAngle_le_pi

/--
[principalAngle_le_pi_div_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Def_4_7.lean)
-/
@[path]
private lemma principalAngle_le_pi_div_two_path
  {d : ℕ}
  {u v : EuclideanSpace ℝ (Fin d)} :
-- imply
  principalAngle u v ≤ π / 2 :=
-- proof
  principalAngle_le_pi_div_two

/--
[principalAngle_comm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Def_4_7.lean)
-/
@[path]
private lemma principalAngle_comm_path
  {d : ℕ}
  {u v : EuclideanSpace ℝ (Fin d)} :
-- imply
  principalAngle u v = principalAngle v u :=
-- proof
  principalAngle_comm


-- created on 2026-10-23
-- updated on 2026-12-14
