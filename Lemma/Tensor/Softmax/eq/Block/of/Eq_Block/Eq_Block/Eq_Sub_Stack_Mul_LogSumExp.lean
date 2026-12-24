import Lemma.Matrix.All_EqGetS_Sub_Min.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS
import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append
import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS
open Matrix Hyperreal Int List Vector
open scoped Matrix Transpose
set_option maxHeartbeats 500000


/--
Upper-triangular relative-distance band softmax in compact block form.
The compact table stores clipped signed-distance biases. The block `z`
packs each window of `A + V'` minus that window's log-sum-exp, with
`-∞` padding on the truncated last rows. Softmax of `A + V` under the
upper band equals the two stacks of `exp z`, with zeros outside the band.
This is the log-domain form of the
[Matrix upper-band reassembly](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append.upper_triangle)
on `A + V`.
-/
@[path]
private lemma main
  [NeZero (u : ℕ)]
  [NeZero (n : ℕ)]
  {k : ℕ}
  {r : Fin n → ℤ}
  {w : Fin (2 * k + 1) → ℝ}
  {V : ℝ ^ [n, n]}
  {V' : ℝ ^ [n, u ⊓ n]}
-- given
  (A : ℝ ^ [n, n])
  (h_V : V = [i < n] [j < n]
    w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _))
  (h_V' : V' = [i < n] [j < u ⊓ n]
    w[(((k : ℤ) + clip (r[(n - 1) ⊓ (i + j : ℕ)]'(by omega) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)) :
-- imply
  have : Fact (n - u ⊓ n + u ⊓ n = n) := ⟨by have := inf_le_right (a := u) (b := n); omega⟩
  have : ∀ i : Fin (n - u ⊓ n), Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i + u ⊓ n : ℕ) : ℤ), 1⟩ n = u ⊓ n) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (u ⊓ n), Fact (Slice.length ⟨((i + n - u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = u ⊓ n - i) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by have := i.isLt; have := inf_le_right (a := u) (b := n); omega⟩
  have : ∀ i : Fin (u ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((u ⊓ n - i : ℕ) : ℤ), 1⟩ (u ⊓ n) = u ⊓ n - i) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (u ⊓ n), Fact (u ⊓ n - i + (i : ℕ) = u ⊓ n) := fun i => ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin n, Fact (Slice.length ⟨((i : ℕ) : ℤ), ((n ⊓ (i + u) : ℕ) : ℤ), 1⟩ n = n ⊓ (i + u) - i) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin n, Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((n ⊓ (i + u) - i : ℕ) : ℤ), 1⟩ (u ⊓ n) = n ⊓ (i + u) - i) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by have := i.isLt; have := inf_le_right (a := u) (b := n); omega⟩
  have : ∀ i : Fin (n - u ⊓ n), Fact ((i : ℕ) + u ⊓ n + (n - i - u ⊓ n) = n) := fun i => ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (u ⊓ n), Fact ((i : ℕ) + n - u ⊓ n + (u ⊓ n - i) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := u) (b := n); omega⟩
  let z : ℝ* ^ [n, u ⊓ n] :=
    (Matrix.vstack
      ([i < n - u ⊓ n] ((A[(i : ℕ), (i : ℕ):(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ) + V'[(i : ℕ)] : Fin (u ⊓ n) → ℝ*))
      ([i < u ⊓ n] (((A[(i + n - u ⊓ n : ℕ), (i + n - u ⊓ n : ℕ):(n : ℕ)] : Fin (u ⊓ n - i) → ℝ) + (V'[(i + n - u ⊓ n : ℕ), :(u ⊓ n - i : ℕ)] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
      ℝ* ^ [n, u ⊓ n]) - (([i < n] (((A[i, (i : ℕ):(n ⊓ (i + u) : ℕ)] : Fin (n ⊓ (i + u) - i) → ℝ) + (V'[i, :(n ⊓ (i + u) - i : ℕ)] : Fin (n ⊓ (i + u) - i) → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) :
      Fin 1 → Fin n → ℝ*)ᵀ
  (((A + V : ℝ ^ [n, n]) : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    (Matrix.vstack
      ([i < n - u ⊓ n] ((0 : Fin i → ℝ*) ++ ((z[(i : ℕ)]'(by have := i.isLt; omega)).exp : Fin (u ⊓ n) → ℝ*) ++ (0 : Fin (n - i - u ⊓ n) → ℝ*) : Fin n → ℝ*))
      ([i < u ⊓ n] ((0 : Fin (i + n - u ⊓ n) → ℝ*) ++ ((z[(i + n - u ⊓ n : ℕ)]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[:(u ⊓ n - i : ℕ)].exp : Fin (u ⊓ n - i) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) := by
-- proof
  intro hrows hFtop hFtail hFpref hpad hFwin hFwin' hleft hright z
  have top (i : Fin (n - u ⊓ n)) :
    ((A[(i : ℕ), (i : ℕ):(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ) + V'[(i : ℕ)] : Fin (u ⊓ n) → ℝ*) =
      ((((A + V : ℝ ^ [n, n]) : ℝ* ^ [n, n])[(i : ℕ)]'(by have := i.isLt; omega))[(i : ℕ):(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*) :=
    (Function.add_getSliceFin_of_eq (hFtop i).out (hFtop i).out rfl
      (All_EqGetS.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.upper_part h_V h_V' i) A[(i : ℕ)]).1
  have bottom (i : Fin (u ⊓ n)) :
    ((A[(i + n - u ⊓ n : ℕ), (i + n - u ⊓ n : ℕ):(n : ℕ)] : Fin (u ⊓ n - i) → ℝ) + (V'[(i + n - u ⊓ n : ℕ), :(u ⊓ n - i : ℕ)] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) =
      ((((A + V : ℝ ^ [n, n]) : ℝ* ^ [n, n])[(i + n - u ⊓ n : ℕ)]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(i + n - u ⊓ n : ℕ):(n : ℕ)] : Fin (u ⊓ n - i) → ℝ*) :=
    (Function.add_getSliceFin_of_eq (hFtail i).out (hFtail i).out rfl
      (All_EqGetS_Sub_Min.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS h_V h_V' i)
      A[(i + n - u ⊓ n : ℕ)]).1
  have norm (i : Fin n) :
    (((A[i, (i : ℕ):(n ⊓ (i + u) : ℕ)] : Fin (n ⊓ (i + u) - i) → ℝ) + (V'[i, :(n ⊓ (i + u) - i : ℕ)] : Fin (n ⊓ (i + u) - i) → ℝ)).exp.sum.log) =
      (A + V : ℝ ^ [n, n])[i, (i : ℕ):(n ⊓ (i + u) : ℕ)].exp.sum.log := by
    have hVslice := Get.Eq_Stack_Get_Add_ClipSubGetS.Eq_Stack_Get_Add_ClipSubGetS.upper_triangle
      (u := u ⊓ n) h_V h_V' i
    have hlen : n ⊓ (i + u) - (i : ℕ) = n ⊓ ((i : ℕ) + u ⊓ n) - (i : ℕ) := by
      have := i.isLt
      omega
    have hFwinU : Fact (Slice.length ⟨((i : ℕ) : ℤ), ((n ⊓ ((i : ℕ) + u ⊓ n) : ℕ) : ℤ), 1⟩ n =
        n ⊓ ((i : ℕ) + u ⊓ n) - i) := ⟨by rw [LengthSlice.eq.SubMin]; have := i.isLt; omega⟩
    have hFwinU' : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((n ⊓ ((i : ℕ) + u ⊓ n) - i : ℕ) : ℤ), 1⟩ (u ⊓ n) =
        n ⊓ ((i : ℕ) + u ⊓ n) - i) := ⟨by rw [LengthSlice.eq.SubMin]; have := i.isLt; have := inf_le_right (a := u) (b := n); omega⟩
    refine (Function.add_getSliceFin_of_eq (hFwin i).out (hFwin i).out rfl ?_ A[i]).2
    funext t
    have ht : (t : ℕ) < n ⊓ ((i : ℕ) + u ⊓ n) - i := by
      have := t.isLt
      omega
    let t' : Fin (n ⊓ ((i : ℕ) + u ⊓ n) - i) := ⟨t, ht⟩
    have hL :
      (V[i, (i : ℕ):(n ⊓ (i + u) : ℕ)] : Fin (n ⊓ (i + u) - i) → ℝ) t =
        V[i] ⟨(i : ℕ) + t, by have := i.isLt; have := t.isLt; omega⟩ := by
      rw [GetCast.eq.Get.of.Eq.fun (hFwin i).out]
      rw [GetGet_Slice.eq.Get_Add.fun]
      rfl
    have hL' :
      (V[i, (i : ℕ):(n ⊓ ((i : ℕ) + u ⊓ n) : ℕ)] : Fin (n ⊓ ((i : ℕ) + u ⊓ n) - i) → ℝ) t' =
        V[i] ⟨(i : ℕ) + t, by have := i.isLt; have := t.isLt; omega⟩ := by
      rw [GetCast.eq.Get.of.Eq.fun hFwinU.out]
      rw [GetGet_Slice.eq.Get_Add.fun]
      rfl
    have hR :
      (V'[i, :(n ⊓ (i + u) - i : ℕ)] : Fin (n ⊓ (i + u) - i) → ℝ) t =
        V'[i] ⟨t, by have := t.isLt; have := i.isLt; have := inf_le_right (a := u) (b := n); omega⟩ := by
      rw [GetCast.eq.Get.of.Eq.fun (hFwin' i).out]
      erw [GetGet_Slice.eq.Get_Add.fun (a := 0) (b := n ⊓ (i + u) - i)]
      simp
    have hR' :
      (V'[i, :(n ⊓ ((i : ℕ) + u ⊓ n) - i : ℕ)] : Fin (n ⊓ ((i : ℕ) + u ⊓ n) - i) → ℝ) t' =
        V'[i] ⟨t, by have := t.isLt; have := i.isLt; have := inf_le_right (a := u) (b := n); omega⟩ := by
      rw [GetCast.eq.Get.of.Eq.fun hFwinU'.out]
      erw [GetGet_Slice.eq.Get_Add.fun (a := 0) (b := n ⊓ ((i : ℕ) + u ⊓ n) - i)]
      simp [t']
    erw [hL, hR, ← hL', ← hR']
    exact congrFun hVslice t'
  have hM := XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append.upper_triangle (u := u) (A + V)
  have hMinN : n ⊓ u ≤ n := inf_le_left
  let B : ℝ ^ [n, n] := A + V
  let zS : ℝ* ^ [n, u ⊓ n] :=
    (Matrix.vstack
      ([i < n - u ⊓ n] (((B : ℝ* ^ [n, n])[(i : ℕ)]'(by have := i.isLt; omega))[(i : ℕ):(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
      ([i < u ⊓ n] ((((B : ℝ* ^ [n, n])[(i + n - u ⊓ n : ℕ)]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(i + n - u ⊓ n : ℕ):(n : ℕ)] : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
      ℝ* ^ [n, u ⊓ n]) - (([i < n] (B[i, (i : ℕ):(n ⊓ (i + u) : ℕ)].exp.sum.log : ℝ*) : Fin n → ℝ*) :
      Fin 1 → Fin n → ℝ*)ᵀ
  have hzS (r : Fin n) (c : Fin (u ⊓ n)) :
    zS r c =
      (if h : (r : ℕ) + c < n then ((B r ⟨(r : ℕ) + c, h⟩ : ℝ) : ℝ*) else -∞) - (B[r, (r : ℕ):(n ⊓ (r + u) : ℕ)].exp.sum.log : ℝ*) := by
    have sub_get (M : ℝ* ^ [n, u ⊓ n]) (v : Fin n → Fin 1 → ℝ*) :
      (M - v) r c = M r c - v r 0 := rfl
    have htr (v : Fin n → ℝ*) : (((v : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ) r 0 = v r := rfl
    unfold zS
    rw [sub_get, htr]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : (r : ℕ) < n - u ⊓ n then
      rw [dite_eq_left hr]
      have hlt : (r : ℕ) + c < n := by
        have := c.isLt
        have := (hFtop ⟨r, hr⟩).out
        omega
      rw [dite_eq_left hlt]
      congr 1
      rw [GetCast.eq.Get.of.Eq.fun (h := (hFtop ⟨r, hr⟩).out)]
      simp only [Fin.cast]
      rw [GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
      apply congrArg (fun q => ((B r q : ℝ) : ℝ*))
      apply Fin.ext
      simp
    else
      rw [dite_eq_right hr]
      have hle : n - u ⊓ n ≤ (r : ℕ) := Nat.le_of_not_gt hr
      let k : Fin (u ⊓ n) := ⟨(r : ℕ) - (n - u ⊓ n), by have := r.isLt; omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hpad k).out)]
      simp only [Fin.cast]
      rw [GetAppend.eq.Ite_Get.fun]
      if hc : (r : ℕ) + c < n then
        have hcond : (c : ℕ) < u ⊓ n - k.val := by
          have := c.isLt
          have := r.isLt
          simp [k]
          omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        rw [GetCast.eq.Get.of.Eq.fun (h := (hFtail k).out)]
        simp only [Fin.cast]
        rw [GetGet_Slice.eq.Get_Add.fun]
        simp only [GetElem.getElem]
        have hrow : (⟨(k : ℕ) + n - u ⊓ n, by have := k.isLt; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp [k]
          omega
        rw [hrow]
        congr 1
        apply congrArg (fun q => ((B r q : ℝ) : ℝ*))
        apply Fin.ext
        simp
        omega
      else
        have hcond : ¬ (c : ℕ) < u ⊓ n - k.val := by
          intro hlt
          exact hc (by have := r.isLt; simp [k] at hlt; omega)
        rw [dite_eq_right hcond, dite_eq_right hc]
        congr 1
        exact mul_one (-∞ : ℝ*)
  have hscatS (p q : Fin n) :
    (Matrix.vstack
      ([t < n - u ⊓ n] ((0 : Fin t → ℝ*) ++ ((zS[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (u ⊓ n) → ℝ*) ++ (0 : Fin (n - t - u ⊓ n) → ℝ*) : Fin n → ℝ*))
      ([t < u ⊓ n] ((0 : Fin (t + n - u ⊓ n) → ℝ*) ++ ((zS[(t + n - u ⊓ n : ℕ)]'(by have := t.isLt; have := inf_le_right (a := u) (b := n); omega))[:(u ⊓ n - t : ℕ)].exp : Fin (u ⊓ n - t) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) p q =
      if hpq : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u then
        (zS p ⟨(q : ℕ) - p, by have := p.isLt; have := q.isLt; have := inf_le_right (a := u) (b := n); omega⟩).exp
      else
        0 := by
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hp : (p : ℕ) < n - u ⊓ n then
      have : Fact ((p : ℕ) + u ⊓ n + (n - p - u ⊓ n) = n) := hleft ⟨p, hp⟩
      rw [dite_eq_left hp]
      rw [GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [GetAppend.eq.Ite_Get.fun]
      if hqL : (q : ℕ) < p + u ⊓ n then
        rw [dite_eq_left (by omega)]
        rw [GetAppend.eq.Ite_Get.fun]
        simp only [Fin.val_cast, Pi.zero_apply]
        if hq0 : (q : ℕ) < p then
          rw [dite_eq_left hq0]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u) := by omega
          rw [dite_eq_right this]
        else
          rw [dite_eq_right hq0]
          have hband : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u := by
            have := inf_le_right (a := u) (b := n)
            have hpU : u ⊓ n = u ∨ u ⊓ n = n := min_choice u n
            omega
          rw [dite_eq_left hband]
          apply congrArg Hyperreal.exp
          apply congrArg (zS p)
          apply Fin.ext
          simp
          omega
      else
        rw [dite_eq_right (by omega)]
        have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u) := by
          have := inf_le_right (a := u) (b := n)
          have hpU : u ⊓ n = u ∨ u ⊓ n = n := min_choice u n
          omega
        rw [dite_eq_right this]
        simp
    else
      have hle : n - u ⊓ n ≤ (p : ℕ) := Nat.le_of_not_gt hp
      let k : Fin (u ⊓ n) := ⟨(p : ℕ) - (n - u ⊓ n), by have := p.isLt; omega⟩
      have : Fact ((k : ℕ) + n - u ⊓ n + (u ⊓ n - k) = n) := hright k
      rw [dite_eq_right hp]
      rw [GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [GetAppend.eq.Ite_Get.fun]
      simp only [Pi.zero_apply, Fin.val_cast]
      if hq0 : (q : ℕ) < p then
        have : (q : ℕ) < (k : ℕ) + n - u ⊓ n := by simp [k]; omega
        rw [dite_eq_left this]
        have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u) := by omega
        rw [dite_eq_right this]
      else
        have hqge : (p : ℕ) ≤ q := Nat.le_of_not_gt hq0
        if hband : (q : ℕ) < p + u then
          rw [dite_eq_right (by simp; omega)]
          erw [GetCast.eq.Get.of.Eq.fun (h := by simpa [k] using (hFpref k).out)]
          simp only [Fin.cast]
          have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((u ⊓ n - ((p : ℕ) - (n - u ⊓ n)) : ℕ) : ℤ), 1⟩ (u ⊓ n) =
              u ⊓ n - ((p : ℕ) - (n - u ⊓ n))) := by
            simpa [k] using hFpref k
          have hidxS : (q : ℕ) - ((p : ℕ) - (n - u ⊓ n) + n - u ⊓ n) < Slice.length ⟨((0 : ℕ) : ℤ), ((u ⊓ n - ((p : ℕ) - (n - u ⊓ n)) : ℕ) : ℤ), 1⟩ (u ⊓ n) := by
            have hlen' := (hFpref k).out
            have := q.isLt
            have := p.isLt
            simp [k] at hlen' ⊢
            rw [hlen']
            omega
          change Hyperreal.exp
            ((zS[(p : ℕ) - (n - u ⊓ n) + n - u ⊓ n]'(by have := p.isLt; omega)).getSliceFin
              ⟨((0 : ℕ) : ℤ), ((u ⊓ n - ((p : ℕ) - (n - u ⊓ n)) : ℕ) : ℤ), 1⟩
              ⟨(q : ℕ) - ((p : ℕ) - (n - u ⊓ n) + n - u ⊓ n), hidxS⟩) =
            _
          rw [GetGet_Slice.eq.Get_Add.fun]
          have hband' : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u := ⟨hqge, hband⟩
          rw [dite_eq_left hband']
          have hrow : (⟨(k : ℕ) + n - u ⊓ n, by have := k.isLt; omega⟩ : Fin n) = p := by
            apply Fin.ext
            simp [k]
            omega
          simp only [GetElem.getElem]
          rw [hrow]
          apply congrArg Hyperreal.exp
          apply congrArg (zS p)
          apply Fin.ext
          simp
          omega
        else
          exact (hband (by have := q.isLt; have := p.isLt; have := inf_le_right (a := u) (b := n); have := inf_le_left (a := u) (b := n); omega)).elim
      all_goals try exact (hright k).out
  have hrowsM : n - n ⊓ u + n ⊓ u = n := Nat.sub_add_cancel inf_le_left
  have : Fact (n - n ⊓ u + n ⊓ u = n) := ⟨hrowsM⟩
  have hFtopM (i : Fin (n - n ⊓ u)) : Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i + n ⊓ u : ℕ) : ℤ), 1⟩ n = n ⊓ u) := by
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    omega
  have hFtailM (i : Fin (n ⊓ u)) : Fact (Slice.length ⟨((n - n ⊓ u + i : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = n ⊓ u - i) := by
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    omega
  have hFprefM (i : Fin (n ⊓ u)) : Fact (Slice.length ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i : ℕ) : ℤ), 1⟩ (n ⊓ u) = n ⊓ u - i) := by
    refine ⟨?_⟩
    have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((n ⊓ u - i : ℕ) : ℤ), 1⟩ := by
      congr 1
      exact (Int.natCast_sub (le_of_lt i.isLt)).symm
    rw [hs, LengthSlice.eq.SubMin]
    omega
  have hpadM (i : Fin (n ⊓ u)) : Fact (n ⊓ u - i + (i : ℕ) = n ⊓ u) :=
    ⟨Nat.sub_add_cancel (le_of_lt i.isLt)⟩
  have hleftM (i : Fin (n - n ⊓ u)) : Fact ((i : ℕ) + n ⊓ u + (n - i - n ⊓ u) = n) :=
    ⟨by have := i.isLt; omega⟩
  have hrightM (i : Fin (n ⊓ u)) : Fact (n - n ⊓ u + i + (n ⊓ u - i) = n) :=
    ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin n, Fact (Slice.length ⟨((i : ℕ) : ℤ), ((n ⊓ (i + u) : ℕ) : ℤ), 1⟩ n = n ⊓ (i + u) - i) := hFwin
  have : ∀ i : Fin (n - n ⊓ u), Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i + n ⊓ u : ℕ) : ℤ), 1⟩ n = n ⊓ u) := hFtopM
  have : ∀ i : Fin (n ⊓ u), Fact (Slice.length ⟨((n - n ⊓ u + i : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = n ⊓ u - i) := hFtailM
  have : ∀ i : Fin (n ⊓ u), Fact (n ⊓ u - i + (i : ℕ) = n ⊓ u) := hpadM
  let zM : ℝ ^ [n, n ⊓ u] :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (B[i, (i : ℕ):(i + n ⊓ u : ℕ)] : Fin (n ⊓ u) → ℝ))
      ([i < n ⊓ u] ((B[n - n ⊓ u + i, (n - n ⊓ u + i : ℕ):(n : ℕ)] : Fin (n ⊓ u - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (n ⊓ u) → ℝ)) :
      ℝ ^ [n, n ⊓ u]) - (([i < n] (B[i, (i : ℕ):(n ⊓ (i + u) : ℕ)].exp.sum.log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  have hzM (r : Fin n) (c : Fin (n ⊓ u)) :
    zM r c =
      (if h : (r : ℕ) + c < n then B r ⟨(r : ℕ) + c, h⟩ else 0) - B[r, (r : ℕ):(n ⊓ (r + u) : ℕ)].exp.sum.log := by
    have sub_get (M : ℝ ^ [n, n ⊓ u]) (v : Fin n → Fin 1 → ℝ) :
      (M - v) r c = M r c - v r 0 := rfl
    have htr (v : Fin n → ℝ) : (((v : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r 0 = v r := rfl
    unfold zM
    rw [sub_get, htr]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrowsM]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : (r : ℕ) < n - n ⊓ u then
      rw [dite_eq_left hr]
      have hlt : (r : ℕ) + c < n := by
        have := c.isLt
        have := (hFtopM ⟨r, hr⟩).out
        omega
      rw [dite_eq_left hlt]
      congr 1
      rw [GetCast.eq.Get.of.Eq.fun (h := (hFtopM ⟨r, hr⟩).out)]
      simp only [Fin.cast]
      rw [GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
    else
      rw [dite_eq_right hr]
      congr 1
      have hle : n - n ⊓ u ≤ (r : ℕ) := Nat.le_of_not_gt hr
      let k : Fin (n ⊓ u) := ⟨(r : ℕ) - (n - n ⊓ u), by have := r.isLt; omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hpadM k).out)]
      simp only [Fin.cast]
      rw [GetAppend.eq.Ite_Get.fun]
      if hc : (r : ℕ) + c < n then
        have hcond : (c : ℕ) < n ⊓ u - k.val := by
          have := c.isLt
          have := r.isLt
          simp [k]
          omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        rw [GetCast.eq.Get.of.Eq.fun (h := (hFtailM k).out)]
        simp only [Fin.cast]
        rw [GetGet_Slice.eq.Get_Add.fun]
        simp only [GetElem.getElem]
        have hrow : (⟨n - n ⊓ u + (k : ℕ), by have := k.isLt; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp [k]
          omega
        rw [hrow]
        apply congrArg (B r)
        apply Fin.ext
        simp
        omega
      else
        have hcond : ¬ (c : ℕ) < n ⊓ u - k.val := by
          intro hlt
          exact hc (by have := r.isLt; simp [k] at hlt; omega)
        rw [dite_eq_right hcond, dite_eq_right hc]
        simp
  have hscatM (p q : Fin n) :
    (Matrix.vstack
      ([t < n - n ⊓ u] ((0 : Fin t → ℝ) ++ ((zM[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (n ⊓ u) → ℝ) ++ (0 : Fin (n - t - n ⊓ u) → ℝ) : Fin n → ℝ))
      ([t < n ⊓ u] ((0 : Fin (n - n ⊓ u + t) → ℝ) ++ ((zM[n - n ⊓ u + t]'(by have := t.isLt; omega))[:n ⊓ u - t].exp : Fin (n ⊓ u - t) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) p q =
      if hpq : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u then
        (zM p ⟨(q : ℕ) - p, by have := p.isLt; have := q.isLt; have := inf_le_left (a := n) (b := u); omega⟩).exp
      else
        0 := by
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrowsM]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hp : (p : ℕ) < n - n ⊓ u then
      have : Fact ((p : ℕ) + n ⊓ u + (n - p - n ⊓ u) = n) := hleftM ⟨p, hp⟩
      rw [dite_eq_left hp]
      rw [GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [GetAppend.eq.Ite_Get.fun]
      if hqL : (q : ℕ) < p + n ⊓ u then
        rw [dite_eq_left (by omega)]
        rw [GetAppend.eq.Ite_Get.fun]
        simp only [Fin.val_cast, Pi.zero_apply]
        if hq0 : (q : ℕ) < p then
          rw [dite_eq_left hq0]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u) := by omega
          rw [dite_eq_right this]
        else
          rw [dite_eq_right hq0]
          have hband : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u := by
            have := inf_le_left (a := n) (b := u)
            have := inf_le_right (a := n) (b := u)
            omega
          rw [dite_eq_left hband]
          apply congrArg Real.exp
          apply congrArg (zM p)
          apply Fin.ext
          simp
          omega
      else
        rw [dite_eq_right (by omega)]
        have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u) := by
          have := inf_le_left (a := n) (b := u)
          have := inf_le_right (a := n) (b := u)
          omega
        rw [dite_eq_right this]
        simp
    else
      have hle : n - n ⊓ u ≤ (p : ℕ) := Nat.le_of_not_gt hp
      let k : Fin (n ⊓ u) := ⟨(p : ℕ) - (n - n ⊓ u), by have := p.isLt; omega⟩
      have : Fact (n - n ⊓ u + (k : ℕ) + (n ⊓ u - k) = n) := hrightM k
      rw [dite_eq_right hp]
      rw [GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [GetAppend.eq.Ite_Get.fun]
      simp only [Pi.zero_apply, Fin.val_cast]
      if hq0 : (q : ℕ) < p then
        have : (q : ℕ) < n - n ⊓ u + k := by simp [k]; omega
        rw [dite_eq_left this]
        have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u) := by omega
        rw [dite_eq_right this]
      else
        have hqge : (p : ℕ) ≤ q := Nat.le_of_not_gt hq0
        if hband : (q : ℕ) < p + u then
          have hlen : Slice.length ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((k : ℕ) : ℤ), 1⟩ (n ⊓ u) = n ⊓ u - k :=
            (hFprefM k).out
          rw [dite_eq_right (by simp; omega)]
          erw [GetCast.eq.Get.of.Eq.fun (h := by simpa [k] using hlen)]
          simp only [Fin.cast]
          have : Fact (Slice.length ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((k : ℕ) : ℤ), 1⟩ (n ⊓ u) = n ⊓ u - k) :=
            hFprefM k
          have hidxM : (q : ℕ) - (n - n ⊓ u + k) < Slice.length ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((k : ℕ) : ℤ), 1⟩ (n ⊓ u) := by
            have hlen' := hlen
            have := q.isLt
            have := p.isLt
            simp [k] at hlen' ⊢
            rw [hlen']
            omega
          change Real.exp
            ((zM[n - n ⊓ u + k]'(by have := k.isLt; omega)).getSliceFin
              ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((k : ℕ) : ℤ), 1⟩
              ⟨(q : ℕ) - (n - n ⊓ u + k), hidxM⟩) =
            _
          have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((k : ℕ) : ℤ), 1⟩ : Slice) =
              ⟨((0 : ℕ) : ℤ), ((n ⊓ u - k : ℕ) : ℤ), 1⟩ := by
            congr 1
            exact (Int.natCast_sub (le_of_lt k.isLt)).symm
          rw [GetSliceFin hs]
          rw [GetGet_Slice.eq.Get_Add.fun]
          have hband' : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u := ⟨hqge, hband⟩
          rw [dite_eq_left hband']
          have hrow : (⟨n - n ⊓ u + (k : ℕ), by have := k.isLt; omega⟩ : Fin n) = p := by
            apply Fin.ext
            simp [k]
            omega
          simp only [GetElem.getElem]
          rw [hrow]
          apply congrArg Real.exp
          apply congrArg (zM p)
          apply Fin.ext
          simp [k]
          omega
        else
          exact (hband (by have := q.isLt; have := p.isLt; have := hle; omega)).elim
      all_goals try exact (hrightM k).out
  unfold z
  simp_rw [top, bottom, norm]
  intro i j
  refine (hM i j).trans (XEq.of.Eq ?_)
  have hcoe (x : ℝ) : Hyperreal.exp (x : ℝ*) = (Real.exp x : ℝ*) := rfl
  change _ = (Matrix.vstack
      ([t < n - u ⊓ n] ((0 : Fin t → ℝ*) ++ ((zS[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (u ⊓ n) → ℝ*) ++ (0 : Fin (n - t - u ⊓ n) → ℝ*) : Fin n → ℝ*))
      ([t < u ⊓ n] ((0 : Fin (t + n - u ⊓ n) → ℝ*) ++ ((zS[(t + n - u ⊓ n : ℕ)]'(by have := t.isLt; have := inf_le_right (a := u) (b := n); omega))[:(u ⊓ n - t : ℕ)].exp : Fin (u ⊓ n - t) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) i j
  rw [hscatS]
  have : ∀ t : Fin (n - n ⊓ u), Fact (Slice.length ⟨((t.val : ℕ) : ℤ), ((t.val : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ n = n ⊓ u) := by
    intro t
    refine ⟨?_⟩
    have hs : (⟨((t.val : ℕ) : ℤ), ((t.val : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((t.val : ℕ) : ℤ), ((t.val + n ⊓ u : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := t.isLt
    omega
  have : ∀ t : Fin (n ⊓ u), Fact (Slice.length ⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + (t.val : ℤ), ((n : ℕ) : ℤ), 1⟩ n = n ⊓ u - t.val) := by
    intro t
    refine ⟨?_⟩
    have hmin : n ⊓ u ≤ n := inf_le_left
    have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + (t.val : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((n - n ⊓ u + t.val : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
      congr 1
      rw [Nat.cast_add, Nat.cast_sub hmin]
    rw [hs, LengthSlice.eq.SubMin]
    have := t.isLt
    omega
  let zMat : ℝ ^ [n, n ⊓ u] :=
    (Matrix.vstack
      ([t < n - n ⊓ u] (B[t, t:t + n ⊓ u] : Fin (n ⊓ u) → ℝ))
      ([t < n ⊓ u] ((B[n - n ⊓ u + t, n - n ⊓ u + t:n] : Fin (n ⊓ u - t) → ℝ) ++ (0 : Fin t → ℝ) : Fin (n ⊓ u) → ℝ)) :
      ℝ ^ [n, n ⊓ u]) - (([t < n] (B[t, t:n ⊓ (t + u)].exp.sum.log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  change
    (↑(Matrix.vstack
      ([t < n - n ⊓ u] ((0 : Fin t → ℝ) ++ ((zMat[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (n ⊓ u) → ℝ) ++ (0 : Fin (n - t - n ⊓ u) → ℝ) : Fin n → ℝ))
      ([t < n ⊓ u] ((0 : Fin (n - n ⊓ u + t) → ℝ) ++ ((zMat[n - n ⊓ u + t]'(by have := t.isLt; omega))[:n ⊓ u - t].exp : Fin (n ⊓ u - t) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) : ℝ* ^ [n, n]) i j =
      _
  have hzMat (r : Fin n) (c : Fin (n ⊓ u)) :
    zMat r c =
      (if h : (r : ℕ) + c < n then B r ⟨(r : ℕ) + c, h⟩ else 0) - B[r, r:n ⊓ (r + u)].exp.sum.log := by
    have sub_get (M : ℝ ^ [n, n ⊓ u]) (v : Fin n → Fin 1 → ℝ) :
      (M - v) r c = M r c - v r 0 := rfl
    have htr (v : Fin n → ℝ) : (((v : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r 0 = v r := rfl
    unfold zMat
    rw [sub_get, htr]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrowsM]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : (r : ℕ) < n - n ⊓ u then
      rw [dite_eq_left hr]
      have hlt : (r : ℕ) + c < n := by
        have := c.isLt
        omega
      rw [dite_eq_left hlt]
      congr 1
      have hFtopMat : Slice.length ⟨((r : ℕ) : ℤ), ((r : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ n = n ⊓ u := by
        have hs : (⟨((r : ℕ) : ℤ), ((r : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((r : ℕ) : ℤ), ((r + n ⊓ u : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [hs, LengthSlice.eq.SubMin]
        have := c.isLt
        omega
      rw [GetCast.eq.Get.of.Eq.fun (h := hFtopMat)]
      simp only [Fin.cast]
      have hs : (⟨((r : ℕ) : ℤ), ((r : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
          ⟨((r : ℕ) : ℤ), ((r + n ⊓ u : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [GetSliceFin hs]
      rw [GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
    else
      rw [dite_eq_right hr]
      congr 1
      have hle : n - n ⊓ u ≤ (r : ℕ) := Nat.le_of_not_gt hr
      let k : Fin (n ⊓ u) := ⟨(r : ℕ) - (n - n ⊓ u), by have := r.isLt; omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hpadM k).out)]
      simp only [Fin.cast]
      rw [GetAppend.eq.Ite_Get.fun]
      if hc : (r : ℕ) + c < n then
        have hcond : (c : ℕ) < n ⊓ u - k.val := by
          have := c.isLt
          have := r.isLt
          simp [k]
          omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        have hFtailMat : Slice.length ⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + (k.val : ℤ), ((n : ℕ) : ℤ), 1⟩ n = n ⊓ u - k.val := by
          have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + (k.val : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
              ⟨((n - n ⊓ u + k.val : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
            congr 1
            rw [Nat.cast_add, Nat.cast_sub hMinN]
          rw [hs, LengthSlice.eq.SubMin]
          have := k.isLt
          omega
        rw [GetCast.eq.Get.of.Eq.fun (h := hFtailMat)]
        simp only [Fin.cast]
        have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + ((r.val - (n - n ⊓ u) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((n - n ⊓ u + (r.val - (n - n ⊓ u)) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
          congr 1
          rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hMinN]
        rw [GetSliceFin hs]
        rw [GetGet_Slice.eq.Get_Add.fun]
        simp only [GetElem.getElem]
        have hrow : (⟨n - n ⊓ u + (k : ℕ), by have := k.isLt; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp [k]
          omega
        rw [hrow]
        apply congrArg (B r)
        apply Fin.ext
        simp
        omega
      else
        have hcond : ¬ (c : ℕ) < n ⊓ u - k.val := by
          intro hlt
          exact hc (by have := r.isLt; simp [k] at hlt; omega)
        rw [dite_eq_right hcond, dite_eq_right hc]
        simp
  have hlogEq (r : Fin n) :
    B[r, r:n ⊓ (r + u)].exp.sum.log = B[r, (r : ℕ):(n ⊓ (r + u) : ℕ)].exp.sum.log := by
    have hs : (⟨((r : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + u), 1⟩ : Slice) =
        ⟨((r : ℕ) : ℤ), ((n ⊓ (r + u) : ℕ) : ℤ), 1⟩ := by
      congr 1
      rw [Nat.cast_min, Nat.cast_add]
    have hlen : Slice.length ⟨((r : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + u), 1⟩ n = Slice.length ⟨((r : ℕ) : ℤ), ((n ⊓ (r + u) : ℕ) : ℤ), 1⟩ n := by
      rw [hs]
    simp only [Function.exp, Function.sum, finsum_eq_sum_of_fintype]
    congr 1
    refine Fintype.sum_equiv (finCongr hlen) _ _ ?_
    intro t
    simp only [finCongr_apply]
    rw [GetSliceFin hs]
    rfl
  have hEq : zMat = zM := by
    ext i j
    rw [hzMat, hzM, hlogEq]
  rw [hEq]
  have hcoeM (M : ℝ ^ [n, n]) : (↑M : ℝ* ^ [n, n]) i j = (M i j : ℝ*) := rfl
  rw [hcoeM, hscatM]
  split_ifs with hband
  ·
    have hlt : (i : ℕ) + ((j : ℕ) - i) < n := by
      have := j.isLt
      omega
    rw [hzS, hzM]
    simp [hlt]
    rw [← Hyperreal.coe_sub, hcoe]
  ·
    rfl


-- created on 2026-09-27
-- updated on 2026-12-24
