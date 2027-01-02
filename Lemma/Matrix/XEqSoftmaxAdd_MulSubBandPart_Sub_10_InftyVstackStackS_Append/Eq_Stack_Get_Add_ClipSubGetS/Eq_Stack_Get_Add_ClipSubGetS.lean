import Lemma.Matrix.All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.Le
import Lemma.Matrix.All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS
import Lemma.Matrix.Get.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS
import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append
open Matrix Hyperreal Int List
open scoped Matrix Transpose
set_option maxHeartbeats 500000


lemma Function.add_getSliceFin_of_eq
  {n m : ℕ}
  {s t : Slice}
  {v : Fin n → ℝ}
  {u : Fin m → ℝ}
-- given
  (h_s : s.length n = m)
  (h_t : t.length n = m)
  (h_st : s = t)
  (h_v : cast (congrArg (fun k => Fin k → ℝ) h_s) (v.getSliceFin s) = u)
  (a : Fin n → ℝ) :
-- imply
  let y := cast (congrArg (fun k => Fin k → ℝ) h_t) (a.getSliceFin t) + u
  (cast (congrArg (fun k => Fin k → ℝ) h_s) (a.getSliceFin s) + u : Fin m → ℝ*) = cast (congrArg (fun k => Fin k → ℝ*) h_t) (((a + v : Fin n → ℝ) : Fin n → ℝ*).getSliceFin t) ∧
    y.exp.sum.log = ((a + v).getSliceFin t).exp.sum.log := by
-- proof
  subst h_st h_s h_v
  exact ⟨rfl, rfl⟩

/--
This block identity uses the clipped signed distance between positions to look up
a scalar bias and adds it to the attention score before softmax.

* Raffel et al., [Exploring the Limits of Transfer Learning with a Unified Text-to-Text Transformer](https://arxiv.org/abs/1910.10683), §2.1.1, describe how T5 groups distances into buckets and adds a scalar bias per bucket before softmax.
* Shaw et al., [Self-Attention with Relative Position Representations](https://arxiv.org/abs/1803.02155), §3.2, use clipped signed distances to look up relative position vectors.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (n : ℕ)]
  {k : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → ℝ}
  {V : ℝ ^ (n × n)}
  {V' : ℝ ^ (n × l ⊓ n)}
-- given
  (A : ℝ ^ (n × n))
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < l ⊓ n]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l ⊓ n : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)) :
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
  let z : ℝ* ^ (n × l ⊓ n) :=
    (Matrix.vstack
      ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) + (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n - l ⊓ n] ((A[(i : ℕ) + l ⊓ n, (i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → ℝ) + V'[(i : ℕ) + l ⊓ n] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ (n × l ⊓ n)) - (([i < n] (((A[i, (i + 1 - l : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) + (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) :
        Fin 1 → Fin n → ℝ*)ᵀ
  (((A + V : ℝ ^ (n × n)) : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - 1 - i) → ℝ*) : Fin n → ℝ*))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ*) ++ (z[i + l ⊓ n]'(by have := i.isLt; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - 1 - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro hrows hn hp hpad hr hw hd hs hl hb hpa hpv hwa hda hdv z i j
  have hL : l ⊓ n ≤ n := inf_le_right
  have : NeZero (l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have top (i : Fin (l ⊓ n)) :
    ((A[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) + (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) : Fin (i + 1) → ℝ*) = ((((A + V : ℝ ^ (n × n)) : ℝ* ^ (n × n))[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:i + 1] : Fin (i + 1) → ℝ*) := by
    exact (Function.add_getSliceFin_of_eq (hpa i).out (hp i).out (by congr 1)
      (All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.Le hL h_V h_V' i) A[(i : ℕ)]).1
  have bottom (i : Fin (n - l ⊓ n)) :
    ((A[(i : ℕ) + l ⊓ n, (i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → ℝ) + V'[(i : ℕ) + l ⊓ n] : Fin (l ⊓ n) → ℝ*) = ((((A + V : ℝ ^ (n × n)) : ℝ* ^ (n × n))[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → ℝ*) := by
    exact (Function.add_getSliceFin_of_eq (hwa i).out (hw i).out (by congr 1)
      (All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS h_V h_V' i) A[(i : ℕ) + l ⊓ n]).1
  have norm (i : Fin n) :
    ((A[i, (i + 1 - l : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) + (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ)).exp.sum.log = (A + V : ℝ ^ (n × n))[i, (i + 1 - l : ℕ):(i : ℤ) + 1].exp.sum.log := by
    exact (Function.add_getSliceFin_of_eq (hda i).out (t := ⟨(i + 1 - l : ℕ), (i : ℤ) + 1, 1⟩)
      (hd i).out
      (by congr 1; omega)
      (Get.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS h_V h_V' i) A[i]).2
  have h := XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.lower_triangle (l := l) (A + V)
  unfold z
  simp_rw [top, bottom, norm]
  exact h i j

@[path]
private lemma tf
  [NeZero (l : ℕ)]
  [NeZero (n : ℕ)]
  {k : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → ℝ}
  {V : ℝ ^ (n × n)}
  {V' : ℝ ^ (n × l ⊓ n)}
-- given
  (A : ℝ ^ (n × n))
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < l ⊓ n]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (j + (i + 1 - l ⊓ n : ℕ))]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)) :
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
  let z : ℝ* ^ (n × l ⊓ n) :=
    (Matrix.vstack
      ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ ((A[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) + (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n + 1 - l ⊓ n] ((A[(i : ℕ) + l ⊓ n - 1, (i : ℕ):(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ) + V'[(i : ℕ) + l ⊓ n - 1] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ (n × l ⊓ n)) - (([i < n] (((A[i, (i + 1 - l ⊓ n : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) + (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) :
        Fin 1 → Fin n → ℝ*)ᵀ
  (((A + V : ℝ ^ (n × n)) : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(Fin.LtVal i))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - i - 1) → ℝ*) : Fin n → ℝ*))
      ([i < n + 1 - l ⊓ n]
        ((0 : Fin i → ℝ*) ++ (z[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro hrows hn hpad hr hd hs hl hb hpa hpv hwa hda hdv hnpos z i j
  have hL : l ⊓ n ≤ n := inf_le_right
  have : NeZero (l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have top (i : Fin (l ⊓ n - 1)) :
    ((A[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) + (V'[(i : ℕ), :(i + 1 : ℕ)] : Fin (i + 1) → ℝ) : Fin (i + 1) → ℝ*) = ((((A + V : ℝ ^ (n × n)) : ℝ* ^ (n × n))[(i : ℕ)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) := by
    exact (Function.add_getSliceFin_of_eq (hpa i).out (hpa i).out rfl
      (All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.Le.tf hL h_V h_V' i) A[(i : ℕ)]).1
  have bottom (i : Fin (n + 1 - l ⊓ n)) :
    ((A[(i : ℕ) + l ⊓ n - 1, (i : ℕ):(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ) + V'[(i : ℕ) + l ⊓ n - 1] : Fin (l ⊓ n) → ℝ*) = ((((A + V : ℝ ^ (n × n)) : ℝ* ^ (n × n))[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega))[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*) := by
    exact (Function.add_getSliceFin_of_eq (hwa i).out (hwa i).out rfl
      (All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.tf h_V h_V' i) A[(i : ℕ) + l ⊓ n - 1]).1
  have norm (i : Fin n) :
    ((A[i, (i + 1 - l ⊓ n : ℕ):(i : ℤ) + 1] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ) + (V'[i, :(l ⊓ n ⊓ (i + 1) : ℕ)] : Fin (l ⊓ n ⊓ (i + 1)) → ℝ)).exp.sum.log = (A + V : ℝ ^ (n × n))[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log := by
    exact (Function.add_getSliceFin_of_eq (hda i).out (t := ⟨(i + 1 - l ⊓ n : ℕ), (i : ℤ) + 1, 1⟩)
      (hd i).out
      (by congr 1; omega)
      (Get.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS h_V h_V' i) A[i]).2
  have h := XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.lower_triangle_tf (l := l) (A + V)
  unfold z
  simp_rw [top, bottom, norm]
  exact h i j


-- created on 2022-03-17
-- updated on 2027-01-02
