import Lemma.Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend
import Lemma.Matrix.RotaryNeg.eq.TRotary
import Lemma.Vector.CosNeg.eq.Cos
import Lemma.Vector.ResizeMap.eq.MapResize
import Lemma.Vector.SinNeg.eq.NegSin
open Fin List Matrix Vector
open scoped Matrix


/--
Transposed half-split rotary identity. The half-split matrix of `θ` is `R`, as in
[the half-split identity](?lemma=Matrix.MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend).

Transposing `R` negates the angle, as in
[R(-θ) = R(θ)ᵀ](?lemma=Matrix.RotaryNeg.eq.TRotary). The first half then mixes with the second half through `sin`, and the second half mixes with the negated first half.
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (x : Fin (d + d) → ℝ) :
-- imply
  have : (d + d) ⊔
    (((⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)
      + (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)) ⊔ (d + d)) = d + d := by
    have h₁ : (⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
      simp only [Function.length, Int.natCast_one]
      rw [LengthSlice.eq.SubMin]
      simp
    have h₀ : (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
      simp only [Int.natCast_one]
      rw [LengthSlice.eq.SubMin]
      simp
    omega
  have : Fact ((d + d) ⊔
    (((⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)
      + (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)) ⊔ (d + d)) = d + d) := ⟨this⟩
  θ.rotaryᵀ *ᵥ x =
    (x * (θ ++ θ).cos +
    (x[d:] ++ -x[:d]) * (θ ++ θ).sin : _) := by
-- proof
  rw [← RotaryNeg.eq.TRotary]
  have append_eq {p q : ℕ} {β : Type} (u : Fin p → β) (v : Fin q → β) :
    u ++ v = (Fin.append u) v := rfl
  let φ := -θ
  have h := MulVecRotary.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppend φ x
  have happ : φ ++ φ = -(θ ++ θ) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp [φ, append_eq, Fin.append_left, Pi.neg_apply]
    · simp only [φ, append_eq, Fin.append_right, Pi.neg_apply]
  have hneg : -x[d:] ++ x[:d] = -(x[d:] ++ -x[:d]) := by
    funext i
    refine Fin.addCases (fun _ => ?_) (fun _ => ?_) i
    · simp [append_eq, Fin.append_left, Pi.neg_apply]
    · simp only [append_eq, Fin.append_right, Pi.neg_apply, neg_neg]
  have hresize {m n : ℕ} (v : Fin m → ℝ) : (-v).resize n = -v.resize n := by
    have hmap : -v = v.map Neg.neg := by
      funext i
      rfl
    rw [hmap, Vector.ResizeMap.eq.MapResize.fun (by simp : Neg.neg (0 : ℝ) = 0) v n]
    funext i
    rfl
  have hmul : (-x[d:] ++ x[:d]) * -(θ ++ θ).sin =
      (x[d:] ++ -x[:d]) * (θ ++ θ).sin := by
    let s := (θ ++ θ).sin
    change (-x[d:] ++ x[:d]) * -s = (x[d:] ++ -x[:d]) * s
    dsimp only [HMul.hMul]
    rw [hneg, hresize, hresize]
    funext i
    unfold Mul.mul
    dsimp [Pi.instMul]
    simp [mul_neg, neg_mul]
  rwa [happ, Vector.CosNeg.eq.Cos.fun, Vector.SinNeg.eq.NegSin.fun, hmul] at h


-- created on 2023-06-09
-- updated on 2026-12-17
