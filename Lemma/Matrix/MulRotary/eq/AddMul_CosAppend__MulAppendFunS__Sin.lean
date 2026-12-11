import Def.Data.Vector.Basic
import Instance.HAdd.FunctionFin.FunctionFin.FunctionFinMax
import Instance.HMul.FunctionFin.FunctionFin.FunctionFinMax
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Matrix.MulRotary_Append.eq.AddMulSAppend
import Lemma.Nat.EqAdd_Mul_DivSub1Sign_2
import Lemma.Vector.EqResize
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Mathlib.Data.Fin.Tuple.Basic
import Notation.Logic.SEq
open Fin List Matrix Nat Vector
open scoped Matrix
set_option maxHeartbeats 400000


/-- The swapped halves are the Python slices of `x`: `-x[d:]` followed by `x[:d]`. -/
private lemma pythonic
  {d : ℕ}
-- given
  (x : Fin (d + d) → ℝ) :
-- imply
  Function.SEq
    (Fin.append (fun a : Fin d => -x[a.natAdd d]) (fun a : Fin d => x[a.castAdd d]))
    (Fin.append (-x[d:]) x[:d]) := by
-- proof
  have h₁ : (⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
    simp only [Function.length, Int.natCast_one]
    rw [LengthSlice.eq.SubMin]
    simp
  have h₀ : (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
    simp only [Int.natCast_one]
    rw [LengthSlice.eq.SubMin]
    simp
  have hlen : d + d =
      (⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) +
      (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) := by
    rw [h₁, h₀]
  have htail : cast (congrArg (fun n => Fin n → ℝ) h₁) (-x[d:]) =
      fun a : Fin d => -x[a.natAdd d] := by
    funext a
    show (cast (congrArg (fun n => Fin n → ℝ) h₁) (-x[d:]))[a] = _
    rw [Vector.GetCast.eq.Get.of.Eq.fun h₁]
    simp only [Pi.neg_apply, GetElem.fin, Function.getSliceFin]
    apply congrArg Neg.neg
    apply congrArg x
    apply Fin.ext
    have hidx := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
      (a := (d : ℤ)) (b := (x.length : ℤ)) (N := d + d) (d := 1) (by decide)
      ⟨a, a.isLt.trans_eq h₁.symm⟩
    dsimp [GetElem.getElem] at hidx ⊢
    simpa [Slice.indices, List.Vector.get, Fin.val_cast, Nat.add_comm, Int.natCast_one,
      Nat.EqAdd_Mul_DivSub1Sign_2] using hidx
  have hhead : cast (congrArg (fun n => Fin n → ℝ) h₀) x[:d] =
      fun a : Fin d => x[a.castAdd d] := by
    funext a
    show (cast (congrArg (fun n => Fin n → ℝ) h₀) x[:d])[a] = _
    rw [Vector.GetCast.eq.Get.of.Eq.fun h₀]
    simp only [GetElem.fin, Function.getSliceFin]
    apply congrArg x
    apply Fin.ext
    have hidx := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
      (a := (0 : ℤ)) (b := (d : ℤ)) (N := d + d) (d := 1) (by decide)
      ⟨a, a.isLt.trans_eq (h₀.symm.trans (congrArg (fun s : Slice => s.length (d + d)) (by simp)))⟩
    dsimp [GetElem.getElem] at hidx ⊢
    have hoff : (Slice.Add_Mul_DivSub1Sign_2 (d + d) (0 : ℤ)).toNat = 0 := by
      unfold Slice.Add_Mul_DivSub1Sign_2
      simp
    rw [hoff, Nat.zero_add] at hidx
    simpa [Slice.indices, List.Vector.get, Fin.val_cast, Int.natCast_one] using hidx
  refine ⟨hlen, ?_⟩
  apply HEq.trans (heq_of_eq _) (cast_heq (congrArg (fun n => Fin n → ℝ) hlen.symm) _)
  rw [← htail, ← hhead]
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  ·
    rw [Fin.append_left]
    have hget := Vector.GetCast.eq.Get.of.Eq.fun hlen.symm (Fin.append (-x[d:]) x[:d]) (a.castAdd _)
    simp only [GetElem.fin] at hget
    rw [hget]
    have hidx : (a.castAdd d).cast hlen =
        (⟨a, a.isLt.trans_eq h₁.symm⟩ : Fin ((⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d))).castAdd _ := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_castAdd]
    rw [hidx, Fin.append_left]
    have hback := Vector.GetCast.eq.Get.of.Eq.fun h₁ (-x[d:]) a
    simp only [GetElem.fin] at hback
    have hsame : a.cast h₁.symm = ⟨a, a.isLt.trans_eq h₁.symm⟩ := by
      apply Fin.ext
      simp [Fin.val_cast]
    simpa [hsame] using hback
  ·
    rw [Fin.append_right]
    have hget := Vector.GetCast.eq.Get.of.Eq.fun hlen.symm (Fin.append (-x[d:]) x[:d]) (a.natAdd _)
    simp only [GetElem.fin] at hget
    rw [hget]
    have hidx : (a.natAdd d).cast hlen =
        (⟨a, a.isLt.trans_eq h₀.symm⟩ : Fin ((⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d))).natAdd _ := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, h₁]
    rw [hidx, Fin.append_right]
    have hback := Vector.GetCast.eq.Get.of.Eq.fun h₀ x[:d] a
    simp only [GetElem.fin] at hback
    have hsame : a.cast h₀.symm = ⟨a, a.isLt.trans_eq h₀.symm⟩ := by
      apply Fin.ext
      simp [Fin.val_cast]
    simpa [hsame] using hback

/-- Applying the half-split rotary matrix to a vector rotates the two halves against
each other: the first half mixes with the negated second half through `sin θ`, and the
second half mixes with the first half.

The interleaved counterpart is
[the same identity](?lemma=Matrix.MulRotary'.eq.Fun_IteEqModular_20SubMulS__AddMulSGet).
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (x : Fin (d + d) → ℝ) :
-- imply
  let y := Fin.append (-x[d:]) x[:d]
  Function.SEq (θ.rotary *ᵥ x)
    (x * (Fin.append θ θ).cos + y * (Fin.append θ θ).sin) := by
-- proof
  intro y
  subst y
  have hp := pythonic x
  have hx : x = Fin.append (fun a : Fin d => x[a.castAdd d]) (fun a : Fin d => x[a.natAdd d]) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [Fin.append_left, GetElem.fin.comm x]
    · simp only [Fin.append_right, GetElem.fin.comm x]
  have h := MulRotary_Append.eq.AddMulSAppend θ (fun a : Fin d => x[a.castAdd d])
    (fun a : Fin d => x[a.natAdd d])
  rw [← hx] at h
  have hpS : SEq (Vector := fun k => Fin k → ℝ)
      (Fin.append (fun a : Fin d => -x[a.natAdd d]) (fun a : Fin d => x[a.castAdd d]))
      (Fin.append (-x[d:]) x[:d]) := by
    simpa [Function.SEq, SEq] using hp
  have happ := SEq.cast.comm hpS
  simp only [GetElem.fin] at h happ
  rw [happ] at h
  have h₁ : (⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
    simp only [Function.length, Int.natCast_one]
    rw [LengthSlice.eq.SubMin]
    simp
  have h₀ : (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d := by
    simp only [Int.natCast_one]
    rw [LengthSlice.eq.SubMin]
    simp
  generalize hA : (⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = A at h ⊢
  generalize hB : (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = B at h ⊢
  have hAd : A = d := hA.symm.trans h₁
  have hBd : B = d := hB.symm.trans h₀
  subst A
  subst B
  exact ⟨rfl, heq_of_eq h⟩


-- created on 2023-06-06
-- updated on 2026-12-11
