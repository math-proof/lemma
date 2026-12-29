import Lemma.Matrix.All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.Le
import Lemma.Matrix.All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS
import Lemma.Matrix.Get.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS
import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append
open Matrix Hyperreal Int List Vector
open scoped Matrix Transpose
set_option maxHeartbeats 800000


private lemma mul_getSliceFin
  {n : ℕ}
-- given
  (v γ : Fin n → ℝ)
  (s : Slice) :
-- imply
  (v * γ).getSliceFin s = v.getSliceFin s * γ.getSliceFin s := by
-- proof
  funext j
  rfl

private lemma add_hadamard_getSliceFin_of_eq
  {n m : ℕ}
  {s t : Slice}
  {v γ : Fin n → ℝ}
  {u : Fin m → ℝ}
-- given
  (h_s : s.length n = m)
  (h_t : t.length n = m)
  (h_st : s = t)
  (h_v : cast (congrArg (fun k => Fin k → ℝ) h_s) ((v * γ).getSliceFin s) = u)
  (a : Fin n → ℝ) :
-- imply
  let y := cast (congrArg (fun k => Fin k → ℝ) h_t) (a.getSliceFin t) + u
  (cast (congrArg (fun k => Fin k → ℝ) h_s) (a.getSliceFin s) + u : Fin m → ℝ*) = cast (congrArg (fun k => Fin k → ℝ*) h_t) (((a + v * γ : Fin n → ℝ) : Fin n → ℝ*).getSliceFin t) ∧
    y.exp.sum.log = ((a + v * γ).getSliceFin t).exp.sum.log := by
-- proof
  subst h_st h_s h_v
  exact ⟨rfl, rfl⟩

/--
Causal PyTorch band softmax whose scores add a clipped relative-distance bias
and a content term \(1 + C' C'^{\mathsf T}\). The compact block stores the
windowed log-softmax of those scores, left-padded by \(-\infty\) on the early
rows, and the two stacks scatter the exponentials back onto the lower triangle.
This is the log-domain form of the
[Matrix PyTorch reassembly](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.lower_triangle)
on the same band.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (n : ℕ)]
  {k d : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → ℝ}
  {C : ℝ ^ (n × d)}
-- given
  (A : ℝ ^ (n × n)) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) < n) := fun i => ⟨Nat.lt_of_lt_of_le i.isLt inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [show ((i : ℕ) : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - 1 - (i : ℕ) + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + l ⊓ n < n) := fun i => ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact (Slice.length ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    rw [show ((i : ℕ) : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega,
      show ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1 = ((i + l ⊓ n + 1 : ℕ) : ℤ) by omega,
      LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin n, Fact (Slice.length ⟨(i + 1 - l : ℕ), (i : ℤ) + 1, 1⟩ n = l ⊓ n ⊓ (i + 1)) := by
    intro i
    rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega, LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) + 1 + (n - 1 - i) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + 1 + l ⊓ n + (n - 1 - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact (Slice.length ⟨((i + 1 : ℕ) : ℤ), ((i + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin n, Fact (Slice.length ⟨((i + 1 - l ⊓ n ⊓ (i + 1) : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ n = l ⊓ n ⊓ (i + 1)) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin n, Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((l ⊓ n ⊓ (i + 1) : ℕ) : ℤ), 1⟩ (l ⊓ n) = l ⊓ n ⊓ (i + 1)) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  let V : ℝ ^ (n × n) := [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' : ℝ ^ (n × l ⊓ n) := [i < n] [j < l ⊓ n]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l ⊓ n : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let C' : ℝ ^ (n × d) := [i < n] (C[i] / √(C[i]².sum))
  let z : ℝ* ^ (n × l ⊓ n) :=
    (Matrix.vstack
      ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) + (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) * (C'[(i : ℕ)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega) ᵥ* (C'[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ + 1) : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n - l ⊓ n] ((A[(i : ℕ) + l ⊓ n, (i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → ℝ) + (V'[(i : ℕ) + l ⊓ n] : Fin (l ⊓ n) → ℝ) * (C'[(i : ℕ) + l ⊓ n]'(by have := i.isLt; omega) ᵥ* (C'[(i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ + 1) : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ (n × l ⊓ n)) - (([i < n] (((A[i, (i + 1 - l : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) + (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) * (C'[i] ᵥ* (C'[(i + 1 - l : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → Fin d → ℝ)ᵀ + 1)).exp.sum.log : ℝ*) : Fin n → ℝ*) :
        Fin 1 → Fin n → ℝ*)ᵀ
  ((([i < n] [j < n] (A[i, j] + V[i, j] * (C'[i] ⬝ᵥ C'[j] + 1)) : ℝ ^ (n × n)) : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - 1 - i) → ℝ*) : Fin n → ℝ*))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ*) ++ (z[i + l ⊓ n]'(by have := i.isLt; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - 1 - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro hrows hn hp hpad hr hw hd hs hl hb hpa hpv hwa hda hdv V V' C' z i j
  let A' : ℝ ^ (n × n) := [i < n] [j < n] (A[i, j] + V[i, j] * (C'[i] ⬝ᵥ C'[j] + 1))
  have hL : l ⊓ n ≤ n := inf_le_right
  have : NeZero (l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have topV := All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.Le (l := l ⊓ n) hL (rfl : V = _) (rfl : V' = _)
  have botV := All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS (l := l ⊓ n) (rfl : V = _) (rfl : V' = _)
  have winV := Get.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS (l := l ⊓ n) (rfl : V = _) (rfl : V' = _)
  have top (i : Fin (l ⊓ n)) :
    ((A[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) + (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) * (C'[(i : ℕ)]'(hn i).out ᵥ* (C'[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ + 1) : Fin (i + 1) → ℝ*) = ((((A' : ℝ ^ (n × n)) : ℝ* ^ (n × n))[i]'(hn i).out)[:i + 1] : Fin (i + 1) → ℝ*) := by
    let q : Fin n := ⟨i, (hn i).out⟩
    let γ (j : Fin n) : ℝ := C'[q] ⬝ᵥ C'[j] + 1
    have hΓ : (C'[(i : ℕ)]'(hn i).out ᵥ* (C'[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ + 1 : Fin (i + 1) → ℝ) = cast (congrArg (fun k => Fin k → ℝ) (hpa i).out) (γ.getSliceFin ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩) := by
      funext t
      dsimp [GetElem.getElem, Function.getSliceFin, Matrix.vecMul, dotProduct, γ]
      rw [GetCast.eq.Get.of.Eq.fun (hpa i).out]
      refine congrArg (· + 1) (Finset.sum_congr rfl ?_)
      intro x _
      refine congrArg (C' q x * ·) ?_
      change (cast (congrArg (fun k => Fin k → Fin d → ℝ) (hpa i).out) ((C' : Fin n → Fin d → ℝ).getSliceFin ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩)) t x = _
      rw [GetCast.eq.Get.of.Eq.fun (hpa i).out]
      rfl
    have hslice :
      cast (congrArg (fun k => Fin k → ℝ) (hpa i).out) ((V[q] * γ).getSliceFin ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩) = (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) * (C'[(i : ℕ)]'(hn i).out ᵥ* (C'[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ + 1) := by
      funext t
      simp only [GetElem.getElem, Pi.mul_apply]
      rw [GetCast.eq.Get.of.Eq.fun (hpa i).out, mul_getSliceFin, Pi.mul_apply]
      refine Eq.trans (congrArg₂ (· * ·) (GetCast.eq.Get.of.Eq.fun (hpa i).out (V[q].getSliceFin _) t).symm (GetCast.eq.Get.of.Eq.fun (hpa i).out (γ.getSliceFin _) t).symm) ?_
      rw [← congrFun hΓ t]
      exact congrArg₂ (· * ·) (congrFun (topV i) t) rfl
    have hA : A'[q] = A[q] + V[q] * γ := by
      funext j
      rfl
    have hfin := (add_hadamard_getSliceFin_of_eq (hpa i).out (hp i).out (by congr 1) hslice A[q]).1
    convert hfin using 1
    ·
      funext t
      simp only [GetElem.getElem, Pi.add_apply, Pi.mul_apply]
      rfl
    ·
      funext u
      simp only [GetElem.getElem]
      erw [GetCast.eq.Get.of.Eq.fun]
      exact (hp i).out
  have bottom (i : Fin (n - l ⊓ n)) :
    ((A[(i : ℕ) + l ⊓ n, (i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → ℝ) + (V'[(i : ℕ) + l ⊓ n] : Fin (l ⊓ n) → ℝ) * (C'[(i : ℕ) + l ⊓ n]'(hr i).out ᵥ* (C'[(i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ + 1) : Fin (l ⊓ n) → ℝ*) = ((((A' : ℝ ^ (n × n)) : ℝ* ^ (n × n))[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → ℝ*) := by
    let q : Fin n := ⟨(i : ℕ) + l ⊓ n, (hr i).out⟩
    let γ (j : Fin n) : ℝ := C'[q] ⬝ᵥ C'[j] + 1
    have hΓ : (C'[(i : ℕ) + l ⊓ n]'(hr i).out ᵥ* (C'[(i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ + 1 : Fin (l ⊓ n) → ℝ) = cast (congrArg (fun k => Fin k → ℝ) (hwa i).out) (γ.getSliceFin ⟨((i + 1 : ℕ) : ℤ), ((i + l ⊓ n + 1 : ℕ) : ℤ), 1⟩) := by
      funext t
      dsimp [GetElem.getElem, Function.getSliceFin, Matrix.vecMul, dotProduct, γ]
      rw [GetCast.eq.Get.of.Eq.fun (hwa i).out]
      refine congrArg (· + 1) (Finset.sum_congr rfl ?_)
      intro x _
      refine congrArg (C' q x * ·) ?_
      change (cast (congrArg (fun k => Fin k → Fin d → ℝ) (hwa i).out) ((C' : Fin n → Fin d → ℝ).getSliceFin ⟨((i + 1 : ℕ) : ℤ), ((i + l ⊓ n + 1 : ℕ) : ℤ), 1⟩)) t x = _
      rw [GetCast.eq.Get.of.Eq.fun (hwa i).out]
      rfl
    have hslice :
      cast (congrArg (fun k => Fin k → ℝ) (hwa i).out) ((V[q] * γ).getSliceFin ⟨((i + 1 : ℕ) : ℤ), ((i + l ⊓ n + 1 : ℕ) : ℤ), 1⟩) = (V'[(i : ℕ) + l ⊓ n] : Fin (l ⊓ n) → ℝ) * (C'[(i : ℕ) + l ⊓ n]'(hr i).out ᵥ* (C'[(i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ + 1) := by
      funext t
      simp only [GetElem.getElem, Pi.mul_apply]
      rw [GetCast.eq.Get.of.Eq.fun (hwa i).out, mul_getSliceFin, Pi.mul_apply]
      refine Eq.trans (congrArg₂ (· * ·) (GetCast.eq.Get.of.Eq.fun (hwa i).out (V[q].getSliceFin _) t).symm (GetCast.eq.Get.of.Eq.fun (hwa i).out (γ.getSliceFin _) t).symm) ?_
      rw [← congrFun hΓ t]
      exact congrArg₂ (· * ·) (congrFun (botV i) t) rfl
    have hA : A'[q] = A[q] + V[q] * γ := by
      funext j
      rfl
    have hfin := (add_hadamard_getSliceFin_of_eq (hwa i).out (hw i).out (by congr 1) hslice A[q]).1
    convert hfin using 1
    ·
      funext t
      simp only [GetElem.getElem, Pi.add_apply, Pi.mul_apply]
      rfl
    ·
      funext u
      simp only [GetElem.getElem]
      erw [GetCast.eq.Get.of.Eq.fun]
      exact (hw i).out
  have norm (i : Fin n) :
    ((A[i, (i + 1 - l : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) + (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) * (C'[i] ᵥ* (C'[(i + 1 - l : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → Fin d → ℝ)ᵀ + 1)).exp.sum.log = A'[i, (i + 1 - l : ℕ):(i : ℤ) + 1].exp.sum.log := by
    let γ (j : Fin n) : ℝ := C'[i] ⬝ᵥ C'[j] + 1
    have hΓ : (C'[i] ᵥ* (C'[(i + 1 - l : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → Fin d → ℝ)ᵀ + 1 : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) = cast (congrArg (fun k => Fin k → ℝ) (hd i).out) (γ.getSliceFin ⟨((i + 1 - l : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩) := by
      funext t
      dsimp [GetElem.getElem, Function.getSliceFin, Matrix.vecMul, dotProduct, γ]
      rw [GetCast.eq.Get.of.Eq.fun (hd i).out]
      refine congrArg (· + 1) (Finset.sum_congr rfl ?_)
      intro x _
      refine congrArg (C' i x * ·) ?_
      change (cast (congrArg (fun k => Fin k → Fin d → ℝ) (hd i).out) ((C' : Fin n → Fin d → ℝ).getSliceFin ⟨((i + 1 - l : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩)) t x = _
      rw [GetCast.eq.Get.of.Eq.fun (hd i).out]
      rfl
    have hslice :
      cast (congrArg (fun k => Fin k → ℝ) (hda i).out) ((V[i] * γ).getSliceFin ⟨((i + 1 - l ⊓ n ⊓ (i + 1) : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩) = (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) * (C'[i] ᵥ* (C'[(i + 1 - l : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → Fin d → ℝ)ᵀ + 1) := by
      funext t
      simp only [GetElem.getElem, Pi.mul_apply]
      rw [GetCast.eq.Get.of.Eq.fun (hda i).out, mul_getSliceFin, Pi.mul_apply]
      refine Eq.trans (congrArg₂ (· * ·) (GetCast.eq.Get.of.Eq.fun (hda i).out (V[i].getSliceFin _) t).symm (GetCast.eq.Get.of.Eq.fun (hda i).out (γ.getSliceFin _) t).symm) ?_
      refine congrArg₂ (· * ·) (congrFun (winV i) t) ?_
      have hγt := congrFun hΓ t
      rw [GetCast.eq.Get.of.Eq.fun (hd i).out] at hγt
      rw [GetCast.eq.Get.of.Eq.fun (hda i).out]
      refine Eq.trans ?_ hγt.symm
      rw [GetGet_Slice.eq.Get_Add.fun, GetGet_Slice.eq.Get_Add.fun]
      apply congrArg γ
      apply Fin.ext
      simp
      omega
    have hA : A'[i] = A[i] + V[i] * γ := by
      funext j
      rfl
    have hfin := (add_hadamard_getSliceFin_of_eq (hda i).out (t := ⟨(i + 1 - l : ℕ), (i : ℤ) + 1, 1⟩) (hd i).out (by congr 1; omega) hslice A[i]).2
    convert hfin using 2
    simp only [GetElem.getElem]
    rw [show A' i = A[i] + V[i] * γ from hA]
    rfl
  have h := XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.lower_triangle (l := l) A'
  unfold z
  simp_rw [top, bottom, norm]
  exact h i j

lemma Function.mul_getSliceFin
  {n : ℕ}
-- given
  (v γ : Fin n → ℝ)
  (s : Slice) :
-- imply
  (v * γ).getSliceFin s = v.getSliceFin s * γ.getSliceFin s := by
-- proof
  funext j
  rfl

lemma Function.add_hadamard_getSliceFin_of_eq
  {n m : ℕ}
  {s t : Slice}
  {v γ : Fin n → ℝ}
  {u : Fin m → ℝ}
-- given
  (h_s : s.length n = m)
  (h_t : t.length n = m)
  (h_st : s = t)
  (h_v : cast (congrArg (fun k => Fin k → ℝ) h_s) ((v * γ).getSliceFin s) = u)
  (a : Fin n → ℝ) :
-- imply
  let y := cast (congrArg (fun k => Fin k → ℝ) h_t) (a.getSliceFin t) + u
  (cast (congrArg (fun k => Fin k → ℝ) h_s) (a.getSliceFin s) + u : Fin m → ℝ*) = cast (congrArg (fun k => Fin k → ℝ*) h_t) (((a + v * γ : Fin n → ℝ) : Fin n → ℝ*).getSliceFin t) ∧
    y.exp.sum.log = ((a + v * γ).getSliceFin t).exp.sum.log := by
-- proof
  subst h_st h_s h_v
  exact ⟨rfl, rfl⟩

/--
Causal TensorFlow band softmax whose scores add a clipped relative-distance bias
and a content term \(1 + C' C'^{\mathsf T}\). The compact block stores the
windowed log-softmax of those scores, left-padded by \(-\infty\) on the early
rows, and the two stacks scatter the exponentials back onto the lower triangle.
-/
@[path]
private lemma tf
  [NeZero (l : ℕ)]
  [NeZero (n : ℕ)]
  {k d : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → ℝ}
  {C : ℝ ^ (n × d)}
-- given
  (A : ℝ ^ (n × n)) :
-- imply
  have : Fact (l ⊓ n - 1 + (n + 1 - l ⊓ n) = n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (l ⊓ n - i - 1 + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n + 1 - l ⊓ n), Fact ((i : ℕ) + l ⊓ n - 1 < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin n, Fact (Slice.length ⟨(i + 1 - l ⊓ n : ℕ), (i : ℤ) + 1, 1⟩ n = l ⊓ n ⊓ (i + 1)) := by
    intro i
    rw [show (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) by omega, LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) + 1 + (n - i - 1) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (n + 1 - l ⊓ n), Fact ((i : ℕ) + l ⊓ n + (n - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (n + 1 - l ⊓ n), Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i + l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin n, Fact (Slice.length ⟨((i + 1 - l ⊓ n ⊓ (i + 1) : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ n = l ⊓ n ⊓ (i + 1)) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin n, Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((l ⊓ n ⊓ (i + 1) : ℕ) : ℤ), 1⟩ (l ⊓ n) = l ⊓ n ⊓ (i + 1)) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : n > 0 := NeZero.pos n
  let V : ℝ ^ (n × n) := [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' : ℝ ^ (n × l ⊓ n) := [i < n] [j < l ⊓ n]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l ⊓ n : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let C' : ℝ ^ (n × d) := [i < n] (C[i] / √(C[i]².sum))
  let z : ℝ* ^ (n × l ⊓ n) :=
    (Matrix.vstack
      ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ ((A[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) + (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) * (C'[(i : ℕ)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega) ᵥ* (C'[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ + 1) : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n + 1 - l ⊓ n] ((A[(i : ℕ) + l ⊓ n - 1, (i : ℕ):(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ) + (V'[(i : ℕ) + l ⊓ n - 1] : Fin (l ⊓ n) → ℝ) * (C'[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega) ᵥ* (C'[(i : ℕ):(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ + 1) : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ (n × l ⊓ n)) - (([i < n] (((A[i, (i + 1 - l ⊓ n : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) + (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) * (C'[i] ᵥ* (C'[(i + 1 - l ⊓ n : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → Fin d → ℝ)ᵀ + 1)).exp.sum.log : ℝ*) : Fin n → ℝ*) :
        Fin 1 → Fin n → ℝ*)ᵀ
  ((([i < n] [j < n] (A[i, j] + V[i, j] * (C'[i] ⬝ᵥ C'[j] + 1)) : ℝ ^ (n × n)) : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(Fin.LtVal i))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - i - 1) → ℝ*) : Fin n → ℝ*))
      ([i < n + 1 - l ⊓ n]
        ((0 : Fin i → ℝ*) ++ (z[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro hrows hn hpad hr hd hs hl hb hpa hpv hwa hda hdv hnpos V V' C' z i j
  let A' : ℝ ^ (n × n) := [i < n] [j < n] (A[i, j] + V[i, j] * (C'[i] ⬝ᵥ C'[j] + 1))
  have hL : l ⊓ n ≤ n := inf_le_right
  have : NeZero (l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have topV := All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.Le.tf (l := l ⊓ n) hL (rfl : V = _) (rfl : V' = _)
  have botV := All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.tf (l := l ⊓ n) (rfl : V = _) (rfl : V' = _)
  have winV := Get.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS (l := l ⊓ n) (rfl : V = _) (rfl : V' = _)
  have top (i : Fin (l ⊓ n - 1)) :
    ((A[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) + (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) * (C'[(i : ℕ)]'(hn i).out ᵥ* (C'[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ + 1) : Fin (i + 1) → ℝ*) = ((((A' : ℝ ^ (n × n)) : ℝ* ^ (n × n))[(i : ℕ)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) := by
    let q : Fin n := ⟨i, (hn i).out⟩
    let γ (j : Fin n) : ℝ := C'[q] ⬝ᵥ C'[j] + 1
    have hΓ : (C'[(i : ℕ)]'(hn i).out ᵥ* (C'[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ + 1 : Fin (i + 1) → ℝ) = cast (congrArg (fun k => Fin k → ℝ) (hpa i).out) (γ.getSliceFin ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩) := by
      funext t
      dsimp [GetElem.getElem, Function.getSliceFin, Matrix.vecMul, dotProduct, γ]
      rw [GetCast.eq.Get.of.Eq.fun (hpa i).out]
      refine congrArg (· + 1) (Finset.sum_congr rfl ?_)
      intro x _
      refine congrArg (C' q x * ·) ?_
      change (cast (congrArg (fun k => Fin k → Fin d → ℝ) (hpa i).out) ((C' : Fin n → Fin d → ℝ).getSliceFin ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩)) t x = _
      rw [GetCast.eq.Get.of.Eq.fun (hpa i).out]
      rfl
    have hslice :
      cast (congrArg (fun k => Fin k → ℝ) (hpa i).out) ((V[q] * γ).getSliceFin ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩) = (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) * (C'[(i : ℕ)]'(hn i).out ᵥ* (C'[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ + 1) := by
      funext t
      simp only [GetElem.getElem, Pi.mul_apply]
      rw [GetCast.eq.Get.of.Eq.fun (hpa i).out, Function.mul_getSliceFin, Pi.mul_apply]
      refine Eq.trans (congrArg₂ (· * ·) (GetCast.eq.Get.of.Eq.fun (hpa i).out (V[q].getSliceFin _) t).symm (GetCast.eq.Get.of.Eq.fun (hpa i).out (γ.getSliceFin _) t).symm) ?_
      rw [← congrFun hΓ t]
      exact congrArg₂ (· * ·) (congrFun (topV i) t) rfl
    have hA : A'[q] = A[q] + V[q] * γ := by
      funext j
      rfl
    have hfin := (Function.add_hadamard_getSliceFin_of_eq (hpa i).out (hpa i).out rfl hslice A[q]).1
    convert hfin using 1
    ·
      funext t
      simp only [GetElem.getElem, Pi.add_apply, Pi.mul_apply]
      rfl
    ·
      funext u
      simp only [GetElem.getElem]
      erw [GetCast.eq.Get.of.Eq.fun]
      exact (hpa i).out
  have bottom (i : Fin (n + 1 - l ⊓ n)) :
    ((A[(i : ℕ) + l ⊓ n - 1, (i : ℕ):(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ) + (V'[(i : ℕ) + l ⊓ n - 1] : Fin (l ⊓ n) → ℝ) * (C'[(i : ℕ) + l ⊓ n - 1]'(hr i).out ᵥ* (C'[(i : ℕ):(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ + 1) : Fin (l ⊓ n) → ℝ*) = ((((A' : ℝ ^ (n × n)) : ℝ* ^ (n × n))[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega))[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*) := by
    let q : Fin n := ⟨(i : ℕ) + l ⊓ n - 1, (hr i).out⟩
    let γ (j : Fin n) : ℝ := C'[q] ⬝ᵥ C'[j] + 1
    have hΓ : (C'[(i : ℕ) + l ⊓ n - 1]'(hr i).out ᵥ* (C'[(i : ℕ):(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ + 1 : Fin (l ⊓ n) → ℝ) = cast (congrArg (fun k => Fin k → ℝ) (hwa i).out) (γ.getSliceFin ⟨((i : ℕ) : ℤ), ((i + l ⊓ n : ℕ) : ℤ), 1⟩) := by
      funext t
      dsimp [GetElem.getElem, Function.getSliceFin, Matrix.vecMul, dotProduct, γ]
      rw [GetCast.eq.Get.of.Eq.fun (hwa i).out]
      refine congrArg (· + 1) (Finset.sum_congr rfl ?_)
      intro x _
      refine congrArg (C' q x * ·) ?_
      change (cast (congrArg (fun k => Fin k → Fin d → ℝ) (hwa i).out) ((C' : Fin n → Fin d → ℝ).getSliceFin ⟨((i : ℕ) : ℤ), ((i + l ⊓ n : ℕ) : ℤ), 1⟩)) t x = _
      rw [GetCast.eq.Get.of.Eq.fun (hwa i).out]
      rfl
    have hslice :
      cast (congrArg (fun k => Fin k → ℝ) (hwa i).out) ((V[q] * γ).getSliceFin ⟨((i : ℕ) : ℤ), ((i + l ⊓ n : ℕ) : ℤ), 1⟩) = (V'[(i : ℕ) + l ⊓ n - 1] : Fin (l ⊓ n) → ℝ) * (C'[(i : ℕ) + l ⊓ n - 1]'(hr i).out ᵥ* (C'[(i : ℕ):(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ + 1) := by
      funext t
      simp only [GetElem.getElem, Pi.mul_apply]
      rw [GetCast.eq.Get.of.Eq.fun (hwa i).out, Function.mul_getSliceFin, Pi.mul_apply]
      refine Eq.trans (congrArg₂ (· * ·) (GetCast.eq.Get.of.Eq.fun (hwa i).out (V[q].getSliceFin _) t).symm (GetCast.eq.Get.of.Eq.fun (hwa i).out (γ.getSliceFin _) t).symm) ?_
      rw [← congrFun hΓ t]
      exact congrArg₂ (· * ·) (congrFun (botV i) t) rfl
    have hA : A'[q] = A[q] + V[q] * γ := by
      funext j
      rfl
    have hfin := (Function.add_hadamard_getSliceFin_of_eq (hwa i).out (hwa i).out rfl hslice A[q]).1
    convert hfin using 1
    ·
      funext t
      simp only [GetElem.getElem, Pi.add_apply, Pi.mul_apply]
      rfl
    ·
      funext u
      simp only [GetElem.getElem]
      erw [GetCast.eq.Get.of.Eq.fun]
      exact (hwa i).out
  have norm (i : Fin n) :
    ((A[i, (i + 1 - l ⊓ n : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) + (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) * (C'[i] ᵥ* (C'[(i + 1 - l ⊓ n : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → Fin d → ℝ)ᵀ + 1)).exp.sum.log = A'[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log := by
    let γ (j : Fin n) : ℝ := C'[i] ⬝ᵥ C'[j] + 1
    have hΓ : (C'[i] ᵥ* (C'[(i + 1 - l ⊓ n : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → Fin d → ℝ)ᵀ + 1 : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) = cast (congrArg (fun k => Fin k → ℝ) (hd i).out) (γ.getSliceFin ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩) := by
      funext t
      dsimp [GetElem.getElem, Function.getSliceFin, Matrix.vecMul, dotProduct, γ]
      rw [GetCast.eq.Get.of.Eq.fun (hd i).out]
      refine congrArg (· + 1) (Finset.sum_congr rfl ?_)
      intro x _
      refine congrArg (C' i x * ·) ?_
      change (cast (congrArg (fun k => Fin k → Fin d → ℝ) (hd i).out) ((C' : Fin n → Fin d → ℝ).getSliceFin ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩)) t x = _
      rw [GetCast.eq.Get.of.Eq.fun (hd i).out]
      rfl
    have hslice :
      cast (congrArg (fun k => Fin k → ℝ) (hda i).out) ((V[i] * γ).getSliceFin ⟨((i + 1 - l ⊓ n ⊓ (i + 1) : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩) = (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) * (C'[i] ᵥ* (C'[(i + 1 - l ⊓ n : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → Fin d → ℝ)ᵀ + 1) := by
      funext t
      simp only [GetElem.getElem, Pi.mul_apply]
      rw [GetCast.eq.Get.of.Eq.fun (hda i).out, Function.mul_getSliceFin, Pi.mul_apply]
      refine Eq.trans (congrArg₂ (· * ·) (GetCast.eq.Get.of.Eq.fun (hda i).out (V[i].getSliceFin _) t).symm (GetCast.eq.Get.of.Eq.fun (hda i).out (γ.getSliceFin _) t).symm) ?_
      refine congrArg₂ (· * ·) (congrFun (winV i) t) ?_
      have hγt := congrFun hΓ t
      rw [GetCast.eq.Get.of.Eq.fun (hd i).out] at hγt
      rw [GetCast.eq.Get.of.Eq.fun (hda i).out]
      refine Eq.trans ?_ hγt.symm
      rw [GetGet_Slice.eq.Get_Add.fun, GetGet_Slice.eq.Get_Add.fun]
      apply congrArg γ
      apply Fin.ext
      simp
      omega
    have hA : A'[i] = A[i] + V[i] * γ := by
      funext j
      rfl
    have hfin := (Function.add_hadamard_getSliceFin_of_eq (hda i).out (t := ⟨(i + 1 - l ⊓ n : ℕ), (i : ℤ) + 1, 1⟩) (hd i).out (by congr 1; omega) hslice A[i]).2
    convert hfin using 2
    simp only [GetElem.getElem]
    rw [show A' i = A[i] + V[i] * γ from hA]
    rfl
  have h := XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.lower_triangle_tf (l := l) A'
  unfold z
  simp_rw [top, bottom, norm]
  exact h i j


-- created on 2022-04-02
-- updated on 2026-12-23
