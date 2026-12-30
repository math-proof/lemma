module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.Enumerative.CentralTrinomialLegendre
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[sqrt3_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma main : (√3 : ℂ) ≠ 0 := by
  have h3r : √3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  exact_mod_cast h3r


/--
[sqrt3_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.sqrt3_ne_zero := @_root_.main


/--
[sqrt_pow_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma sqrt_pow_succ_path (n : ℕ) :
  √((3 : ℝ) ^ (n + 1))
    = √3 * √((3 : ℝ) ^ n) := by
  rw [pow_succ, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 3 ^ n)]
  ring


/--
[sqrt_pow_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.sqrt_pow_succ := @_root_.sqrt_pow_succ_path


/--
[sqrt_pow_succ'](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma sqrt_pow_succ'_path (n : ℕ) (hn : 1 ≤ n) :
  √((3 : ℝ) ^ (n + 1)) = 3 * √((3 : ℝ) ^ (n - 1)) := by
  have hexp : (3 : ℝ) ^ (n + 1) = 9 * (3 : ℝ) ^ (n - 1) := by
    have hn2 : n + 1 = 2 + (n - 1) := by omega
    rw [hn2, pow_add]
    have h9 : (3 : ℝ) ^ (2 : ℕ) = 9 := by norm_num
    rw [h9]
  rw [hexp, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9)]
  have h9 : √9 = 3 := by
    have h93 : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [h93, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  rw [h9]


/--
[sqrt_pow_succ'](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.sqrt_pow_succ' := @_root_.sqrt_pow_succ'_path


/--
[powI_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma powI_succ_path (n : ℕ) :
  Complex.I ^ (n + 1) = Complex.I * Complex.I ^ n :=
  pow_succ' Complex.I n


/--
[powI_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.powI_succ := @_root_.powI_succ_path


/--
[powI_succ'](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma powI_succ'_path (n : ℕ) (hn : 1 ≤ n) :
  Complex.I ^ (n + 1) = -Complex.I ^ (n - 1) := by
  have hn2 : n + 1 = (n - 1) + 2 := by omega
  rw [hn2, pow_add, pow_two, Complex.I_mul_I]
  ring


/--
[powI_succ'](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.powI_succ' := @_root_.powI_succ'_path


/--
[one_sub_two_legPt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma one_sub_two_legPt_path :
  1 - 2 * legPt = -(Complex.I / (√3 : ℂ)) := by
  have h3 := main
  simp only [legPt]
  field_simp
  ring


/--
[one_sub_two_legPt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.one_sub_two_legPt := @_root_.one_sub_two_legPt_path


/--
[leg_scalar](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma leg_scalar_path :
  Complex.I * (√3 : ℂ) * (-(Complex.I / (√3 : ℂ))) = 1 := by
  have hI := Complex.I_mul_I
  have hinv : (√3 : ℂ) * (√3 : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ main
  rw [div_eq_mul_inv]
  calc Complex.I * (√3 : ℂ) * (-(Complex.I * (√3 : ℂ)⁻¹))
    = (Complex.I * Complex.I) * ((√3 : ℂ) * (√3 : ℂ)⁻¹)
      * (-1) := by ring
    _ = (-1) * 1 * (-1) := by rw [hI, hinv]
    _ = 1 := by ring


/--
[leg_scalar](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.leg_scalar := @_root_.leg_scalar_path


/--
[bonnet_n0](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma bonnet_n0_path (j : ℕ) :
  ((0 + 1 : ℕ) : ℤ) * (((0 + 1).choose (j + 1) : ℕ) : ℤ)
    * ((((0 + 1) + (j + 1)).choose (0 + 1) : ℕ) : ℤ)
    = ((2 * 0 + 1 : ℕ) : ℤ)
      * (((((0).choose (j + 1) : ℕ) : ℤ)
        * (((0 + (j + 1)).choose 0 : ℕ) : ℤ))
        + 2 * ((((0).choose j : ℕ) : ℤ) * (((0 + j).choose 0 : ℕ) : ℤ)))
      - ((0 : ℕ) : ℤ) * ((((0 - 1).choose (j + 1) : ℕ) : ℤ)
        * (((((0 - 1) + (j + 1)).choose (0 - 1)) : ℕ) : ℤ)) := by
  cases j with
  | zero => decide
  | succ j =>
    have e01 : (0 : ℕ) - 1 = 0 := by omega
    rw [e01]
    have w1 : ((((0 + 1).choose (j + 1 + 1)) : ℕ) : ℤ) = 0 := by
      exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : 0 + 1 < j + 1 + 1)
    have w2 : ((((0).choose (j + 1 + 1)) : ℕ) : ℤ) = 0 := by
      exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : 0 < j + 1 + 1)
    have w3 : ((((0).choose (j + 1)) : ℕ) : ℤ) = 0 := by
      exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : 0 < j + 1)
    rw [w1, w2, w3]
    simp only [mul_zero, zero_mul, add_zero, sub_self]


/--
[bonnet_n0](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.bonnet_n0 := @_root_.bonnet_n0_path


/--
[bonnet_key_d](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma bonnet_key_d_path (n j : ℕ) (hgt : n + 1 < j + 1) :
  ((n + 1 : ℕ) : ℤ) * (((n + 1).choose (j + 1) : ℕ) : ℤ)
    * ((((n + 1) + (j + 1)).choose (n + 1) : ℕ) : ℤ)
    = ((2 * n + 1 : ℕ) : ℤ)
      * ((((n.choose (j + 1) : ℕ) : ℤ) * (((n + (j + 1)).choose n : ℕ) : ℤ))
        + 2 * ((((n.choose j : ℕ) : ℤ) * (((n + j).choose n : ℕ) : ℤ))))
      - (n : ℤ) * ((((n - 1).choose (j + 1) : ℕ) : ℤ)
        * (((((n - 1) + (j + 1)).choose (n - 1)) : ℕ) : ℤ)) := by
  have w1 : ((((n + 1).choose (j + 1) : ℕ)) : ℤ) = 0 := by
    exact_mod_cast Nat.choose_eq_zero_of_lt hgt
  have w2 : (((n.choose (j + 1) : ℕ)) : ℤ) = 0 := by
    exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : n < j + 1)
  have w3 : (((n.choose j : ℕ)) : ℤ) = 0 := by
    exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : n < j)
  have w4 : ((((n - 1).choose (j + 1) : ℕ)) : ℤ) = 0 := by
    exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : n - 1 < j + 1)
  rw [w1, w2, w3, w4]
  simp only [mul_zero, zero_mul, add_zero, sub_self]


/--
[bonnet_key_d](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.bonnet_key_d := @_root_.bonnet_key_d_path


/--
[bonnet_case_c](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma bonnet_case_c_path (n j : ℕ) (h : j + 1 = n + 1) :
  ((n + 1 : ℕ) : ℤ) * (((n + 1).choose (j + 1) : ℕ) : ℤ)
    * ((((n + 1) + (j + 1)).choose (n + 1) : ℕ) : ℤ)
    = ((2 * n + 1 : ℕ) : ℤ)
      * ((((n.choose (j + 1) : ℕ) : ℤ) * (((n + (j + 1)).choose n : ℕ) : ℤ))
        + 2 * ((((n.choose j : ℕ) : ℤ) * (((n + j).choose n : ℕ) : ℤ))))
      - (n : ℤ) * ((((n - 1).choose (j + 1) : ℕ) : ℤ)
        * (((((n - 1) + (j + 1)).choose (n - 1)) : ℕ) : ℤ)) := by
  have hjn : j = n := by omega
  rw [hjn]
  have z1 : (((n.choose (n + 1) : ℕ)) : ℤ) = 0 := by
    exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : n < n + 1)
  have z2 : ((((n - 1).choose (n + 1) : ℕ)) : ℤ) = 0 := by
    exact_mod_cast Nat.choose_eq_zero_of_lt (by omega : n - 1 < n + 1)
  have o1 : ((((n + 1).choose (n + 1) : ℕ)) : ℤ) = 1 := by
    exact_mod_cast Nat.choose_self (n + 1)
  have o2 : (((n.choose n : ℕ)) : ℤ) = 1 := by
    exact_mod_cast Nat.choose_self n
  have eidx1 : (n + 1) + (n + 1) = 2 * n + 2 := by omega
  have eidx2 : n + n = 2 * n := by omega
  rw [z1, z2, o1, o2, eidx1, eidx2]
  simp only [mul_zero, zero_mul, mul_one, one_mul, zero_add, sub_zero]
  have s1 : ((((2 * n + 1).choose (n + 1) : ℕ)) : ℤ) * ((2 * n + 2 : ℕ) : ℤ)
    = ((((2 * n + 2).choose (n + 1) : ℕ)) : ℤ) * ((n + 1 : ℕ) : ℤ) := by
    have h := Nat.choose_mul_succ_eq (2 * n + 1) (n + 1)
    have e1 : 2 * n + 1 + 1 = 2 * n + 2 := by omega
    rw [e1] at h
    have e2 : 2 * n + 2 - (n + 1) = n + 1 := by omega
    rw [e2] at h
    exact_mod_cast h
  have s2 : ((((2 * n).choose n : ℕ)) : ℤ) * ((2 * n + 1 : ℕ) : ℤ)
    = ((((2 * n + 1).choose (n + 1) : ℕ)) : ℤ) * ((n + 1 : ℕ) : ℤ) := by
    have h := Nat.choose_mul_succ_eq (2 * n) n
    have e1 : 2 * n + 1 - n = n + 1 := by omega
    rw [e1] at h
    have s : (2 * n + 1).choose n = (2 * n + 1).choose (n + 1) :=
      Nat.choose_symm_of_eq_add (by omega : 2 * n + 1 = n + (n + 1))
    rw [s] at h
    exact_mod_cast h
  have hkey : ((n + 1 : ℕ) : ℤ) * ((((2 * n + 2).choose (n + 1) : ℕ)) : ℤ)
    = 2 * ((2 * n + 1 : ℕ) : ℤ) * ((((2 * n).choose n : ℕ)) : ℤ) := by
    have hpos : 0 < n + 1 := by omega
    have hM0 : (0 : ℤ) < ((n + 1 : ℕ) : ℤ) := by exact_mod_cast hpos
    have key : ((n + 1 : ℕ) : ℤ)
      * (((n + 1 : ℕ) : ℤ) * ((((2 * n + 2).choose (n + 1) : ℕ)) : ℤ))
      = ((n + 1 : ℕ) : ℤ)
        * (2 * ((2 * n + 1 : ℕ) : ℤ) * ((((2 * n).choose n : ℕ)) : ℤ)) := by
      push_cast at s1 s2 ⊢
      linear_combination (-((n : ℤ) + 1)) * s1 + (-(2 * (n : ℤ) + 2)) * s2
    exact mul_left_cancel₀ (ne_of_gt hM0) key
  linear_combination hkey


/--
[bonnet_case_c](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.bonnet_case_c := @_root_.bonnet_case_c_path


/--
[bonnet_key](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma bonnet_key_path (n j v : ℕ) (hnav : n = j + 1 + v) :
  ((n + 1 : ℕ) : ℤ) * (((n + 1).choose (j + 1) : ℕ) : ℤ)
    * ((((n + 1) + (j + 1)).choose (n + 1) : ℕ) : ℤ)
    = ((2 * n + 1 : ℕ) : ℤ)
      * ((((n.choose (j + 1) : ℕ) : ℤ) * (((n + (j + 1)).choose n : ℕ) : ℤ))
        + 2 * ((((n.choose j : ℕ) : ℤ) * (((n + j).choose n : ℕ) : ℤ))))
      - (n : ℤ) * ((((n - 1).choose (j + 1) : ℕ) : ℤ)
        * (((((n - 1) + (j + 1)).choose (n - 1)) : ℕ) : ℤ)) := by
  subst hnav
  have e_nm1 : j + 1 + v - 1 = j + v := by omega
  rw [e_nm1]
  have h1Z : ((((j + 1 + v).choose (j + 1) : ℕ)) : ℤ) * ((j + 1 + v + 1 : ℕ) : ℤ)
    = ((((j + 1 + v + 1).choose (j + 1) : ℕ)) : ℤ) * ((v + 1 : ℕ) : ℤ) := by
    have h := Nat.choose_mul_succ_eq (j + 1 + v) (j + 1)
    have e : j + 1 + v + 1 - (j + 1) = v + 1 := by omega
    rw [e] at h
    exact_mod_cast h
  have h2Z : ((((j + 1 + v) + (j + 1)).choose (j + 1 + v) : ℕ) : ℤ)
    * (((j + 1 + v + 1) + (j + 1) : ℕ) : ℤ)
    = ((((j + 1 + v + 1) + (j + 1)).choose (j + 1 + v + 1) : ℕ) : ℤ)
      * ((j + 1 + v + 1 : ℕ) : ℤ) := by
    have h := Nat.choose_mul_succ_eq ((j + 1 + v) + (j + 1)) (j + 1)
    have eA2 : ((j + 1 + v) + (j + 1)) + 1 = (j + 1 + v + 1) + (j + 1) := by omega
    rw [eA2] at h
    have eA2' : (j + 1 + v + 1) + (j + 1) - (j + 1) = j + 1 + v + 1 := by omega
    rw [eA2'] at h
    have sA2 : ((j + 1 + v + 1) + (j + 1)).choose (j + 1)
      = ((j + 1 + v + 1) + (j + 1)).choose (j + 1 + v + 1) :=
      Nat.choose_symm_of_eq_add
        (by omega : (j + 1 + v + 1) + (j + 1) = (j + 1) + (j + 1 + v + 1))
    rw [sA2] at h
    have sB2 : ((j + 1 + v) + (j + 1)).choose (j + 1)
      = ((j + 1 + v) + (j + 1)).choose (j + 1 + v) :=
      Nat.choose_symm_of_eq_add
        (by omega : (j + 1 + v) + (j + 1) = (j + 1) + (j + 1 + v))
    rw [sB2] at h
    exact_mod_cast h
  have h3Z : ((((j + 1 + v).choose (j + 1) : ℕ)) : ℤ) * ((j + 1 : ℕ) : ℤ)
    = ((((j + 1 + v).choose j : ℕ)) : ℤ) * ((v + 1 : ℕ) : ℤ) := by
    have h := Nat.choose_succ_right_eq (j + 1 + v) j
    have e3 : j + 1 + v - j = v + 1 := by omega
    rw [e3] at h
    exact_mod_cast h
  have h4Z : ((((j + 1 + v) + j).choose (j + 1 + v) : ℕ) : ℤ)
    * (((j + 1 + v) + (j + 1) : ℕ) : ℤ)
    = ((((j + 1 + v) + (j + 1)).choose (j + 1 + v) : ℕ) : ℤ)
      * ((j + 1 : ℕ) : ℤ) := by
    have h := Nat.choose_mul_succ_eq ((j + 1 + v) + (j + 1) - 1) (j + 1 + v)
    have eN : (j + 1 + v) + (j + 1) - 1 + 1 = (j + 1 + v) + (j + 1) := by omega
    rw [eN] at h
    have eK : (j + 1 + v) + (j + 1) - (j + 1 + v) = j + 1 := by omega
    rw [eK] at h
    have eC : (j + 1 + v) + (j + 1) - 1 = (j + 1 + v) + j := by omega
    rw [eC] at h
    exact_mod_cast h
  have h5Z : ((((j + v).choose (j + 1) : ℕ)) : ℤ) * ((j + 1 + v : ℕ) : ℤ)
    = ((((j + 1 + v).choose (j + 1) : ℕ)) : ℤ) * ((v : ℕ) : ℤ) := by
    have h := Nat.choose_mul_succ_eq (j + v) (j + 1)
    have e5a : j + v + 1 = j + 1 + v := by omega
    rw [e5a] at h
    have e5b : j + 1 + v - (j + 1) = v := by omega
    rw [e5b] at h
    exact_mod_cast h
  have h6Z : ((((j + v) + (j + 1)).choose (j + v) : ℕ) : ℤ)
    * (((j + 1 + v) + (j + 1) : ℕ) : ℤ)
    = ((((j + 1 + v) + (j + 1)).choose (j + 1 + v) : ℕ) : ℤ)
      * ((j + 1 + v : ℕ) : ℤ) := by
    have h := Nat.choose_mul_succ_eq ((j + v) + (j + 1)) (j + 1)
    have eN6 : ((j + v) + (j + 1)) + 1 = (j + 1 + v) + (j + 1) := by omega
    rw [eN6] at h
    have eK6 : (j + 1 + v) + (j + 1) - (j + 1) = j + 1 + v := by omega
    rw [eK6] at h
    have sD2 : ((j + v) + (j + 1)).choose (j + 1)
      = ((j + v) + (j + 1)).choose (j + v) :=
      Nat.choose_symm_of_eq_add (by omega : (j + v) + (j + 1) = (j + 1) + (j + v))
    rw [sD2] at h
    have sB2 : ((j + 1 + v) + (j + 1)).choose (j + 1)
      = ((j + 1 + v) + (j + 1)).choose (j + 1 + v) :=
      Nat.choose_symm_of_eq_add
        (by omega : (j + 1 + v) + (j + 1) = (j + 1) + (j + 1 + v))
    rw [sB2] at h
    exact_mod_cast h
  have eA : ((v + 1 : ℕ) : ℤ) * ((j + 1 + v + 1 : ℕ) : ℤ)
    * (((((j + 1 + v + 1).choose (j + 1) : ℕ)) : ℤ)
      * ((((j + 1 + v + 1) + (j + 1)).choose (j + 1 + v + 1) : ℕ) : ℤ))
    = ((j + 1 + v + 1 : ℕ) : ℤ) * (((j + 1 + v + 1) + (j + 1) : ℕ) : ℤ)
      * (((((j + 1 + v).choose (j + 1) : ℕ)) : ℤ)
        * ((((j + 1 + v) + (j + 1)).choose (j + 1 + v) : ℕ) : ℤ)) := by
    linear_combination
      (-((j + 1 + v + 1 : ℕ) : ℤ)
        * ((((j + 1 + v + 1) + (j + 1)).choose (j + 1 + v + 1) : ℕ) : ℤ)) * h1Z
      + (-((j + 1 + v + 1 : ℕ) : ℤ)
        * ((((j + 1 + v).choose (j + 1) : ℕ)) : ℤ)) * h2Z
  have eC : ((v + 1 : ℕ) : ℤ) * (((j + 1 + v) + (j + 1) : ℕ) : ℤ)
    * (((((j + 1 + v).choose j : ℕ)) : ℤ)
      * ((((j + 1 + v) + j).choose (j + 1 + v) : ℕ) : ℤ))
    = ((j + 1 : ℕ) : ℤ) * ((j + 1 : ℕ) : ℤ)
      * (((((j + 1 + v).choose (j + 1) : ℕ)) : ℤ)
        * ((((j + 1 + v) + (j + 1)).choose (j + 1 + v) : ℕ) : ℤ)) := by
    linear_combination
      (-(((j + 1 + v) + (j + 1) : ℕ) : ℤ)
        * ((((j + 1 + v) + j).choose (j + 1 + v) : ℕ) : ℤ)) * h3Z
      + (((j + 1 : ℕ) : ℤ) * ((((j + 1 + v).choose (j + 1) : ℕ)) : ℤ)) * h4Z
  have eD : ((j + 1 + v : ℕ) : ℤ) * (((j + 1 + v) + (j + 1) : ℕ) : ℤ)
    * (((((j + v).choose (j + 1) : ℕ)) : ℤ)
      * ((((j + v) + (j + 1)).choose (j + v) : ℕ) : ℤ))
    = ((v : ℕ) : ℤ) * ((j + 1 + v : ℕ) : ℤ)
      * (((((j + 1 + v).choose (j + 1) : ℕ)) : ℤ)
        * ((((j + 1 + v) + (j + 1)).choose (j + 1 + v) : ℕ) : ℤ)) := by
    linear_combination
      ((((j + 1 + v) + (j + 1) : ℕ) : ℤ)
        * ((((j + v) + (j + 1)).choose (j + v) : ℕ) : ℤ)) * h5Z
      + (((v : ℕ) : ℤ) * ((((j + 1 + v).choose (j + 1) : ℕ)) : ℤ)) * h6Z
  push_cast at eA eC eD
  have hM0 : (v + 1) * (j + 1 + v + 1) * ((j + 1 + v) + (j + 1)) * (j + 1 + v)
    ≠ 0 := by
    have hpos : 0
      < (v + 1) * (j + 1 + v + 1) * ((j + 1 + v) + (j + 1)) * (j + 1 + v) := by
      positivity
    exact ne_of_gt hpos
  have hM0Z : ((((v + 1) * (j + 1 + v + 1) * ((j + 1 + v) + (j + 1))
    * (j + 1 + v) : ℕ)) : ℤ) ≠ 0 := by
    exact_mod_cast hM0
  refine mul_left_cancel₀ hM0Z ?_
  push_cast
  linear_combination
    (((j : ℤ) + 1 + (v : ℤ) + 1) * (((j : ℤ) + 1 + (v : ℤ) + (j : ℤ) + 1))
      * ((j : ℤ) + 1 + (v : ℤ))) * eA
    + (((j : ℤ) + 1 + (v : ℤ)) * ((v : ℤ) + 1) * ((j : ℤ) + 1 + (v : ℤ) + 1)) * eD
    + (-(2 * (2 * ((j : ℤ) + 1 + (v : ℤ)) + 1) * ((j : ℤ) + 1 + (v : ℤ) + 1)
      * ((j : ℤ) + 1 + (v : ℤ)))) * eC


/--
[bonnet_key](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.bonnet_key := @_root_.bonnet_key_path


/--
[bl_bonnet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma bl_bonnet_path (n : ℕ) :
  Polynomial.C ((n + 1 : ℕ) : ℤ) * Polynomial.shiftedLegendre (n + 1)
    = Polynomial.C ((2 * n + 1 : ℕ) : ℤ)
      * ((1 - 2 * Polynomial.X) * Polynomial.shiftedLegendre n)
      - Polynomial.C ((n : ℕ) : ℤ) * Polynomial.shiftedLegendre (n - 1) := by
  apply Polynomial.ext
  intro j
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_sub]
  have hexp : (1 - 2 * Polynomial.X) * Polynomial.shiftedLegendre n
    = Polynomial.shiftedLegendre n
      - 2 * (Polynomial.X * Polynomial.shiftedLegendre n) := by
    ring
  rw [hexp]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_ofNat_mul]
  cases j with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    have h0 : ∀ a : ℕ, (Polynomial.shiftedLegendre a).coeff 0 = 1 := by
      intro a
      rw [Polynomial.coeff_shiftedLegendre]
      simp
    simp only [h0]
    push_cast
    ring
  | succ j =>
    rw [Polynomial.coeff_X_mul]
    simp only [Polynomial.coeff_shiftedLegendre]
    have hp : ((-1 : ℤ) ^ (j + 1)) = (-1 : ℤ) ^ j * (-1) := pow_succ (-1 : ℤ) j
    rw [hp]
    by_cases hn0 : n = 0
    · subst hn0
      have hB := bonnet_n0_path j
      linear_combination ((-1 : ℤ) ^ j * -1) * hB
    · rcases lt_trichotomy (j + 1) (n + 1) with hlt | heq | hgt
      · have hle : j + 1 ≤ n := by omega
        obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hle
        have hB := bonnet_key_path n j v hv
        linear_combination ((-1 : ℤ) ^ j * -1) * hB
      · have hB := bonnet_case_c_path n j heq
        linear_combination ((-1 : ℤ) ^ j * -1) * hB
      · have hB := bonnet_key_d_path n j hgt
        linear_combination ((-1 : ℤ) ^ j * -1) * hB


/--
[bl_bonnet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.bl_bonnet := @_root_.bl_bonnet_path


/--
[bl_bonnet_eval](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma bl_bonnet_eval_path (n : ℕ) :
  ((n + 1 : ℕ) : ℂ) * legVal (n + 1)
    = ((2 * n + 1 : ℕ) : ℂ) * (-(Complex.I / (√3 : ℂ))) * legVal n
      - (n : ℂ) * legVal (n - 1) := by
  have h := congrArg (Polynomial.aeval legPt) (bl_bonnet_path n)
  simp only [map_sub, map_mul, map_natCast, map_one, map_ofNat,
    Polynomial.aeval_X] at h
  rw [one_sub_two_legPt_path] at h
  simp only [legVal] at ⊢
  linear_combination h


/--
[bl_bonnet_eval](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.bl_bonnet_eval := @_root_.bl_bonnet_eval_path


/--
[legSeq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma legSeq_zero_path : legSeq 0 = 1 := by
  have hleg0 : Polynomial.shiftedLegendre 0 = 1 := by simp [Polynomial.shiftedLegendre]
  simp only [legSeq, legVal, hleg0, map_one, pow_zero, Real.sqrt_one,
    Complex.ofReal_one, mul_one]


/--
[legSeq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.legSeq_zero := @_root_.legSeq_zero_path


/--
[legSeq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma legSeq_one_path : legSeq 1 = 1 := by
  have hleg1 : Polynomial.shiftedLegendre 1 = 1 - 2 * Polynomial.X := by
    simp [Polynomial.shiftedLegendre, Finset.sum_range_succ]
    ring
  have g1 : legVal 1 = -(Complex.I / (√3 : ℂ)) := by
    simp only [legVal, hleg1, map_sub, map_one, map_mul, map_ofNat,
      Polynomial.aeval_X]
    exact one_sub_two_legPt_path
  have s1 : (√((3 : ℝ) ^ 1) : ℂ) = (√3 : ℂ) := by rw [pow_one]
  have hI1 : Complex.I ^ 1 = Complex.I := pow_one Complex.I
  simp only [legSeq, hI1, s1, g1]
  exact leg_scalar_path


/--
[legSeq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.legSeq_one := @_root_.legSeq_one_path


/--
[tri_zero_legendre](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma tri_zero_legendre_path : trinomialCoefficient 0 0 = 1 := by
  simp [trinomialCoefficient]


/--
[tri_zero_legendre](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.tri_zero_legendre := @_root_.tri_zero_legendre_path


/--
[tri_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma tri_one_path : trinomialCoefficient 1 1 = 1 := by
  unfold trinomialCoefficient
  simp [pow_one, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X,
    Polynomial.coeff_X_pow]


/--
[tri_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.tri_one := @_root_.tri_one_path


/--
[base0](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma base0_path : triSeq 0 = legSeq 0 := by
simp [triSeq, tri_zero_legendre_path, legSeq_zero_path]


/--
[base0](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.base0 := @_root_.base0_path


/--
[base1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma base1_path : triSeq 1 = legSeq 1 := by
simp [triSeq, tri_one_path, legSeq_one_path]


/--
[base1](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.base1 := @_root_.base1_path


/--
[f_rec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma f_rec_path (n : ℕ) :
  ((n + 1 : ℕ) : ℂ) * legSeq (n + 1)
    = ((2 * n + 1 : ℕ) : ℂ) * legSeq n + 3 * (n : ℂ) * legSeq (n - 1) := by
  by_cases hn0 : n = 0
  · subst hn0
    change ((1 : ℕ) : ℂ) * legSeq 1
      = ((1 : ℕ) : ℂ) * legSeq 0 + 3 * ((0 : ℕ) : ℂ) * legSeq 0
    rw [legSeq_zero_path, legSeq_one_path]
    simp
  · have hn1 : 1 ≤ n := by omega
    have hB := bl_bonnet_eval_path n
    have hI1 := powI_succ_path n
    have hs1 : (√((3 : ℝ) ^ (n + 1)) : ℂ)
      = (√3 : ℂ) * (√((3 : ℝ) ^ n) : ℂ) := by
      exact_mod_cast sqrt_pow_succ_path n
    have ht := leg_scalar_path
    have hI2 := powI_succ'_path n hn1
    have hs2 : (√((3 : ℝ) ^ (n + 1)) : ℂ)
      = 3 * (√((3 : ℝ) ^ (n - 1)) : ℂ) := by
      exact_mod_cast sqrt_pow_succ'_path n hn1
    simp only [legSeq]
    linear_combination
      (Complex.I ^ (n + 1) * (√((3 : ℝ) ^ (n + 1)) : ℂ)) * hB
      + (((2 * n + 1 : ℕ) : ℂ) * legVal n * (-(Complex.I / (√3 : ℂ)))
        * (√((3 : ℝ) ^ (n + 1)) : ℂ)) * hI1
      + (((2 * n + 1 : ℕ) : ℂ) * legVal n * (-(Complex.I / (√3 : ℂ)))
        * Complex.I * Complex.I ^ n) * hs1
      + (((2 * n + 1 : ℕ) : ℂ) * legVal n * Complex.I ^ n
        * (√((3 : ℝ) ^ n) : ℂ)) * ht
      + (-(n : ℂ) * legVal (n - 1) * 3
        * (√((3 : ℝ) ^ (n - 1)) : ℂ)) * hI2
      + (-(n : ℂ) * legVal (n - 1) * Complex.I ^ (n + 1)) * hs2


/--
[f_rec](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.f_rec := @_root_.f_rec_path


/--
[h_tri](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma h_tri_path (n : ℕ) :
  ((n + 1 : ℕ) : ℂ) * triSeq (n + 1)
    = ((2 * n + 1 : ℕ) : ℂ) * triSeq n + 3 * (n : ℂ) * triSeq (n - 1) := by
  have h := centralTrinomialCoeff_three_term_recurrence n
  unfold triSeq
  exact_mod_cast h


/--
[h_tri](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.h_tri := @_root_.h_tri_path


/--
[tri_eq_leg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma tri_eq_leg_path (n : ℕ) : triSeq n = legSeq n := by
  have key : ∀ m : ℕ,
    triSeq m = legSeq m ∧ triSeq (m + 1) = legSeq (m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨base0_path, base1_path⟩
    | succ m ih =>
      obtain ⟨h0, h1⟩ := ih
      refine ⟨h1, ?_⟩
      have ht := h_tri_path (m + 1)
      have hf := f_rec_path (m + 1)
      have e : m + 1 - 1 = m := by omega
      rw [e] at ht hf
      rw [h0, h1] at ht
      have hpos : 0 < m + 1 + 1 := by omega
      have hC : (((m + 1 + 1 : ℕ)) : ℂ) ≠ 0 := by
        exact_mod_cast (ne_of_gt hpos)
      rw [← hf] at ht
      exact mul_left_cancel₀ hC ht
  exact (key n).1


/--
[tri_eq_leg](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
public abbrev MetaMathlibExt.tri_eq_leg := @_root_.tri_eq_leg_path


/--
[centralTrinomialCoeff_eq_legendre_specialValue](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/CentralTrinomialLegendre.lean)
-/
@[path]
private lemma centralTrinomialCoeff_eq_legendre_specialValue_path
  {n : ℕ} :
-- imply
  (trinomialCoefficient n n : ℂ) =
    Complex.I ^ n * (√((3 : ℝ) ^ n) : ℂ) *
    Polynomial.aeval ((1 + Complex.I / (√3 : ℂ)) / 2)
    (Polynomial.shiftedLegendre n) := by
-- proof
  change triSeq n = legSeq n
  exact tri_eq_leg_path n


-- created on 2026-10-20
-- updated on 2026-12-30