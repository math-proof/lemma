module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Notation.LocalGL2_Kirillov
public import Def.LocalGL2_Kirillov
public import Def.AutomorphicForm_ConstantTerm
public import Instance.NumberField_Completion_Finite
public import Lemma.Int.V.eq.R
public import Lemma.Int.IsOpenUnitBall
open scoped Classical LocalGL2_Kirillov
open AutomorphicForm IsDedekindDomain NumberField
open Int
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


noncomputable section


variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

@[path]
private lemma main
-- given
  (r : Γ) :
-- imply
  IsOpen {x : F | Valued.v x < (r : WithZero (Multiplicative ℤ))} := by
-- proof
  obtain ⟨c, hc⟩ := Int.V.eq.R v r
  have hset : {x : F | Valued.v x < (r : WithZero (Multiplicative ℤ))} =
      (fun x : F => c⁻¹ * x) ⁻¹' {y : F | Valued.v y < (1 : WithZero (Multiplicative ℤ))} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, map_mul, map_inv₀, hc]
    constructor
    ·
      intro hx
      calc
        _ < ((r : WithZero (Multiplicative ℤ)))⁻¹ * (r : WithZero (Multiplicative ℤ)) :=
          mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr (inv_ne_zero r.ne_zero))
        _ = 1 := inv_mul_cancel₀ r.ne_zero
    ·
      intro hx
      have h := mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr r.ne_zero)
      rwa [← mul_assoc, mul_inv_cancel₀ r.ne_zero, one_mul, mul_one] at h
  rw [hset]
  exact (Int.IsOpenUnitBall v).preimage (continuous_const.mul continuous_id)


end


-- created on 2026-10-25
-- updated on 2026-12-30