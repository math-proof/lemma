module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.QuantumInformation.Finite.TsirelsonTight
open Matrix
open MathlibExt.QuantumInformation.Finite.TsirelsonTight
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[sqrt2_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma main : 0 < √2 :=
  Real.sqrt_pos.mpr (by norm_num)


/--
[sqrt2_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.sqrt2_pos := @_root_.main



/--
[sqrt2_ne](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma sqrt2_ne_path : √2 ≠ 0 :=
  ne_of_gt main


/--
[sqrt2_ne](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.sqrt2_ne := @_root_.sqrt2_ne_path



/--
[sqrt2_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma sqrt2_mul_self_path : √2 * √2 = 2 := by
  have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rwa [pow_two] at h


/--
[sqrt2_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.sqrt2_mul_self := @_root_.sqrt2_mul_self_path



/--
[s_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma s_ne_zero_path : s ≠ 0 := by
  unfold s
  intro h
  have h' : ((((√2)⁻¹ : ℝ) : ℂ) = (((0 : ℝ)) : ℂ)) := by
    rw [h, Complex.ofReal_zero]
  have h2 : (√2)⁻¹ = 0 := Complex.ofReal_inj.mp h'
  exact inv_ne_zero sqrt2_ne_path h2


/--
[s_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.s_ne_zero := @_root_.s_ne_zero_path



/--
[u_mul_s](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma u_mul_s_path : u * s = 1 := by
  unfold u s
  rw [← Complex.ofReal_mul]
  have h : √2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ sqrt2_ne_path
  rw [h, Complex.ofReal_one]


/--
[u_mul_s](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.u_mul_s := @_root_.u_mul_s_path



/--
[u_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma u_mul_self_path : u * u = 2 := by
  unfold u
  rw [← Complex.ofReal_mul, sqrt2_mul_self_path]
  simp


/--
[u_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.u_mul_self := @_root_.u_mul_self_path



/--
[s_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma s_mul_self_path : s * s = 1 / 2 := by
  unfold s
  rw [← Complex.ofReal_mul]
  have h : (√2)⁻¹ * (√2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, sqrt2_mul_self_path]
  rw [h, Complex.ofReal_inv]
  have h2 : (((2 : ℝ)) : ℂ) = 2 := by simp
  rw [h2, div_eq_mul_inv, one_mul]


/--
[s_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.s_mul_self := @_root_.s_mul_self_path



/--
[s_star](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma s_star_path : star s = s := by
  unfold s
  simp


/--
[s_star](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.s_star := @_root_.s_star_path



/--
[A₀_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₀_inv_path : A₀ ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, A₀]


/--
[A₀_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₀_inv := @_root_.A₀_inv_path



/--
[A₁_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₁_inv_path : A₁ ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, A₁]


/--
[A₁_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₁_inv := @_root_.A₁_inv_path



/--
[B₀_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma B₀_inv_path : B₀ ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, B₀] <;>
    linear_combination 2 * s_mul_self_path


/--
[B₀_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.B₀_inv := @_root_.B₀_inv_path



/--
[B₁_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma B₁_inv_path : B₁ ^ 2 = 1 := by
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, B₁] <;>
    linear_combination 2 * s_mul_self_path


/--
[B₁_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.B₁_inv := @_root_.B₁_inv_path



/--
[A₀_sa](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₀_sa_path : star A₀ = A₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, A₀]


/--
[A₀_sa](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₀_sa := @_root_.A₀_sa_path



/--
[A₁_sa](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₁_sa_path : star A₁ = A₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, A₁]


/--
[A₁_sa](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₁_sa := @_root_.A₁_sa_path



/--
[B₀_sa](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma B₀_sa_path : star B₀ = B₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, B₀, s, Complex.conj_ofReal]


/--
[B₀_sa](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.B₀_sa := @_root_.B₀_sa_path



/--
[B₁_sa](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma B₁_sa_path : star B₁ = B₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, B₁, s, Complex.conj_ofReal]


/--
[B₁_sa](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.B₁_sa := @_root_.B₁_sa_path



/--
[A₀B₀_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₀B₀_comm_path : A₀ * B₀ = B₀ * A₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, A₀, B₀]


/--
[A₀B₀_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₀B₀_comm := @_root_.A₀B₀_comm_path



/--
[A₀B₁_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₀B₁_comm_path : A₀ * B₁ = B₁ * A₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, A₀, B₁]


/--
[A₀B₁_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₀B₁_comm := @_root_.A₀B₁_comm_path



/--
[A₁B₀_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₁B₀_comm_path : A₁ * B₀ = B₀ * A₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, A₁, B₀]


/--
[A₁B₀_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₁B₀_comm := @_root_.A₁B₀_comm_path



/--
[A₁B₁_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₁B₁_comm_path : A₁ * B₁ = B₁ * A₁ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, A₁, B₁]


/--
[A₁B₁_comm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₁B₁_comm := @_root_.A₁B₁_comm_path



/--
[B₀_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma B₀_mulVec_v_path : B₀ *ᵥ v = ![1 / 2, 1 / 2, 1 / 2, -1 / 2] := by
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B₀, v, s_mul_self_path, neg_div]


/--
[B₀_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.B₀_mulVec_v := @_root_.B₀_mulVec_v_path



/--
[B₁_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma B₁_mulVec_v_path : B₁ *ᵥ v = ![1 / 2, -1 / 2, -1 / 2, -1 / 2] := by
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, B₁, v, s_mul_self_path, neg_div]


/--
[B₁_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.B₁_mulVec_v := @_root_.B₁_mulVec_v_path



/--
[A₀B₀_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₀B₀_mulVec_v_path : (A₀ * B₀) *ᵥ v = ![1 / 2, 1 / 2, -1 / 2, 1 / 2] := by
  rw [← Matrix.mulVec_mulVec, B₀_mulVec_v_path]
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, A₀] <;> ring


/--
[A₀B₀_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₀B₀_mulVec_v := @_root_.A₀B₀_mulVec_v_path



/--
[A₀B₁_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₀B₁_mulVec_v_path : (A₀ * B₁) *ᵥ v = ![1 / 2, -1 / 2, 1 / 2, 1 / 2] := by
  rw [← Matrix.mulVec_mulVec, B₁_mulVec_v_path]
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, A₀] <;> ring


/--
[A₀B₁_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₀B₁_mulVec_v := @_root_.A₀B₁_mulVec_v_path



/--
[A₁B₀_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₁B₀_mulVec_v_path : (A₁ * B₀) *ᵥ v = ![1 / 2, -1 / 2, 1 / 2, 1 / 2] := by
  rw [← Matrix.mulVec_mulVec, B₀_mulVec_v_path]
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, A₁]


/--
[A₁B₀_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₁B₀_mulVec_v := @_root_.A₁B₀_mulVec_v_path



/--
[A₁B₁_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma A₁B₁_mulVec_v_path : (A₁ * B₁) *ᵥ v = ![-1 / 2, -1 / 2, 1 / 2, -1 / 2] := by
  rw [← Matrix.mulVec_mulVec, B₁_mulVec_v_path]
  ext k
  fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, A₁]


/--
[A₁B₁_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.A₁B₁_mulVec_v := @_root_.A₁B₁_mulVec_v_path



/--
[chsh_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma chsh_mulVec_v_path :
  (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) *ᵥ v = ![2, 0, 0, 2] := by
  have hAdd : (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) *ᵥ v =
    ((A₀ * B₀) *ᵥ v + (A₀ * B₁) *ᵥ v + (A₁ * B₀) *ᵥ v - (A₁ * B₁) *ᵥ v) := by
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.add_mulVec]
  rw [hAdd, A₀B₀_mulVec_v_path, A₀B₁_mulVec_v_path, A₁B₀_mulVec_v_path, A₁B₁_mulVec_v_path]
  ext k
  fin_cases k <;> simp <;> ring


/--
[chsh_mulVec_v](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.chsh_mulVec_v := @_root_.chsh_mulVec_v_path



/--
[v_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma v_ne_zero_path : v ≠ 0 := by
  intro h
  have h0 : v 0 = (0 : Fin 4 → ℂ) 0 := by rw [h]
  simp [v, s_ne_zero_path] at h0


/--
[v_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.v_ne_zero := @_root_.v_ne_zero_path



/--
[mu_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma mu_eq_path : ((↑(2 * √2) : ℂ)) = 2 * u := by
  unfold u
  rw [Complex.ofReal_mul]
  simp


/--
[mu_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.mu_eq := @_root_.mu_eq_path



/--
[mu_mul_s](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma mu_mul_s_path : ((↑(2 * √2) : ℂ)) * s = 2 := by
  rw [mu_eq_path, mul_assoc, u_mul_s_path, mul_one]


/--
[mu_mul_s](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.mu_mul_s := @_root_.mu_mul_s_path



/--
[mu_smul_s](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma mu_smul_s_path : ((↑(2 * √2) : ℂ)) • s = 2 := by
  rw [smul_eq_mul]
  exact mu_mul_s_path


/--
[mu_smul_s](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.mu_smul_s := @_root_.mu_smul_s_path



/--
[two_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma two_eq_path : (2 : ℂ) = 2 * ((√2 : ℝ) : ℂ) * s := by
  have h := mu_mul_s_path
  push_cast at h
  exact h.symm


/--
[two_eq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
public abbrev MathlibExt.QuantumInformation.Finite.TsirelsonTight.two_eq := @_root_.two_eq_path



/--
[tsirelson_bound_tight](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/QuantumInformation/Finite/TsirelsonTight.lean)
-/
@[path]
private lemma tsirelson_bound_tight_path
  :
-- imply
  ∃ (A₀ A₁ B₀ B₁ : Matrix (Fin 4) (Fin 4) ℂ),
    IsCHSHTuple A₀ A₁ B₀ B₁ ∧
    Module.End.HasEigenvalue
    (Matrix.toLin' (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁))
    ((↑(2 * √2) : ℂ)) := by
-- proof
  refine ⟨A₀, A₁, B₀, B₁,
    ⟨A₀_inv_path, A₁_inv_path, B₀_inv_path, B₁_inv_path, A₀_sa_path, A₁_sa_path, B₀_sa_path, B₁_sa_path,
      A₀B₀_comm_path, A₀B₁_comm_path, A₁B₀_comm_path, A₁B₁_comm_path⟩, ?_⟩
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
  refine ⟨?_, v_ne_zero_path⟩
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, chsh_mulVec_v_path]
  ext k
  fin_cases k <;> simp [v, mu_mul_s_path, smul_eq_mul, -Complex.ofReal_mul]


-- created on 2026-10-20
-- updated on 2026-12-30