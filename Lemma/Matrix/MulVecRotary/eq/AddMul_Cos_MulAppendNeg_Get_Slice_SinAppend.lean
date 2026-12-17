import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.HAdd.FunctionFin.FunctionFin.FunctionFinMax
import Instance.HMul.FunctionFin.FunctionFin.FunctionFinMax
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Matrix.MulRotary_Append.eq.AddMulSAppend
import Lemma.Vector.EqResize
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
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
    ((fun a : Fin d => -x[a.natAdd d]) ++ (fun a : Fin d => x[a.castAdd d]))
    (-x[d:] ++ x[:d]) := by
-- proof
  have h₁ : (⟨(d : ℤ), (x.length : ℤ), (1 : ℤ)⟩ : Slice).length (d + d) = d := by
    simp only [Function.length]
    rw [LengthSlice.eq.SubMin]
    simp
  have h₀ : (⟨(0 : ℤ), (d : ℤ), (1 : ℤ)⟩ : Slice).length (d + d) = d := by
    change (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) = d
    simp only [Int.natCast_one]
    rw [LengthSlice.eq.SubMin]
    simp
  have hlen : d + d =
      (⟨(d : ℤ), (x.length : ℤ), (1 : ℤ)⟩ : Slice).length (d + d) +
      (⟨(0 : ℤ), (d : ℤ), (1 : ℤ)⟩ : Slice).length (d + d) := by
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
  have append_eq {n m : ℕ} {β : Type} (u : Fin n → β) (v : Fin m → β) :
    u ++ v = (Fin.append u) v := rfl
  refine ⟨hlen, ?_⟩
  apply HEq.trans (heq_of_eq _) (cast_heq (congrArg (fun n => Fin n → ℝ) hlen.symm) _)
  rw [← htail, ← hhead]
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  ·
    conv_lhs => rw [append_eq, Fin.append_left]
    have hget := Vector.GetCast.eq.Get.of.Eq.fun hlen.symm (-x[d:] ++ x[:d]) (a.castAdd _)
    simp only [GetElem.fin] at hget
    rw [hget]
    have hidx : (a.castAdd d).cast hlen =
        (⟨a, a.isLt.trans_eq h₁.symm⟩ : Fin ((⟨(d : ℤ), (x.length : ℤ), (1 : ℤ)⟩ : Slice).length (d + d))).castAdd _ := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_castAdd]
    rw [hidx]
    conv_rhs => rw [append_eq, Fin.append_left]
    have hback := Vector.GetCast.eq.Get.of.Eq.fun h₁ (-x[d:]) a
    simp only [GetElem.fin] at hback
    have hsame : a.cast h₁.symm = ⟨a, a.isLt.trans_eq h₁.symm⟩ := by
      apply Fin.ext
      simp [Fin.val_cast]
    simpa [hsame] using hback
  ·
    conv_lhs => rw [append_eq, Fin.append_right]
    have hget := Vector.GetCast.eq.Get.of.Eq.fun hlen.symm (-x[d:] ++ x[:d]) (a.natAdd _)
    simp only [GetElem.fin] at hget
    rw [hget]
    have hidx : (a.natAdd d).cast hlen =
        (⟨a, a.isLt.trans_eq h₀.symm⟩ : Fin ((⟨(0 : ℤ), (d : ℤ), (1 : ℤ)⟩ : Slice).length (d + d))).natAdd _ := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, h₁]
    rw [hidx]
    conv_rhs => rw [append_eq, Fin.append_right]
    have hback := Vector.GetCast.eq.Get.of.Eq.fun h₀ x[:d] a
    simp only [GetElem.fin] at hback
    have hsame : a.cast h₀.symm = ⟨a, a.isLt.trans_eq h₀.symm⟩ := by
      apply Fin.ext
      simp [Fin.val_cast]
    simpa [hsame] using hback

/-- Heterogeneous addition/multiplication only resize their operands; once all lengths
agree with `N`, the resizes disappear and the result is heterogeneously equal to the
ordinary sum of products with `y` cast to length `N`. -/
private lemma heq_het_rhs
  {L P Q N : ℕ}
-- given
  (u : L = N) (v : P = N) (w : Q = N)
  (x c s : Fin N → ℝ) (y : Fin L → ℝ) :
-- imply
  (x * c).resize Q + (y.resize P * s.resize P).resize Q ≍
    x * c + cast (congrArg (fun k => Fin k → ℝ) u) y * s := by
-- proof
  subst u
  subst v
  subst w
  apply heq_of_eq
  simp [Vector.EqResize.fun]

/-- Applying the half-split rotary matrix to a vector rotates the two halves against
each other: the first half mixes with the negated second half through `sin θ`, and the
second half mixes with the first half.

The interleaved counterpart is
[the same identity](?lemma=Matrix.MulVecRotary'.eq.Stack_IteEqMod_20_AddMulSGet).
The 2D implementation for row-column grid positions is
[the 2D rotary position encoding](?lemma=Matrix.MulVecRotaryGet_Get.eq.AddMul_Cos_MulAppendNeg_Get_Slice_SinAppendGetS_Get).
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
  θ.rotary *ᵥ x =
    (x * (θ ++ θ).cos + (-x[d:] ++ x[:d]) * (θ ++ θ).sin : _) := by
-- proof
  intro hlen _
  have hp := pythonic x
  have append_eq {n m : ℕ} {β : Type} (u : Fin n → β) (v : Fin m → β) :
    u ++ v = (Fin.append u) v := rfl
  have hx : x = (fun a : Fin d => x[a.castAdd d]) ++ (fun a : Fin d => x[a.natAdd d]) := by
    funext i
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · simp only [append_eq, Fin.append_left, GetElem.fin.comm x]
    · simp only [append_eq, Fin.append_right, GetElem.fin.comm x]
  have h := MulRotary_Append.eq.AddMulSAppend θ (fun a : Fin d => x[a.castAdd d])
    (fun a : Fin d => x[a.natAdd d])
  rw [append_eq] at hx
  rw [← hx] at h
  have hpS : SEq (Vector := fun k => Fin k → ℝ)
      ((fun a : Fin d => -x[a.natAdd d]) ++ (fun a : Fin d => x[a.castAdd d]))
      (-x[d:] ++ x[:d]) := by
    simpa [Function.SEq, SEq] using hp
  have happ := SEq.cast.comm hpS
  simp only [GetElem.fin] at h happ
  rw [append_eq] at happ
  rw [happ] at h
  have hP : (((⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) + (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)) ⊔ (d + d)) = d + d := by
    omega
  have hs : SEq (Vector := fun k => Fin k → ℝ) (θ.rotary *ᵥ x)
      (x * (θ ++ θ).cos + (-x[d:] ++ x[:d]) * (θ ++ θ).sin) := by
    refine ⟨hlen.symm, ?_⟩
    exact heq_of_eq h |>.trans (heq_het_rhs (N := d + d)
      (P := ((⟨(d : ℤ), (x.length : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d) + (⟨((0 : ℕ) : ℤ), (d : ℤ), ((1 : ℕ) : ℤ)⟩ : Slice).length (d + d)) ⊔ (d + d))
      (pythonic x).1.symm hP hlen x
      (θ ++ θ).cos (θ ++ θ).sin
      (-x[d:] ++ x[:d])).symm
  exact SEq.cast.comm hs


-- created on 2023-06-06
-- updated on 2026-12-17
