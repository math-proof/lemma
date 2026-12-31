import Lemma.Matrix.XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Theorem.Matrix.EqSum₁.Type
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Instance.CoeDep.FunctionFin_Function.Type.Matrix_Fin
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.Vector.EqGetIndices.of.Lt_Min
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
open Matrix Vector Hyperreal List
open scoped Matrix Transpose
set_option maxHeartbeats 500000


/--
Cross-attention between two blocks of lengths \(k\) and \(n-k\).
The mask is zeros on the diagonal blocks and ones off diagonal, so the first
\(k\) queries attend only to keys \(k:n\) and the remaining queries attend only
to keys \(:k\). This is the complementary direction of packed-sequence attention.
The block-diagonal mask keeps packed sequences from cross-contamination
(Krell et al., [Efficient Sequence Packing without Cross-contamination](https://arxiv.org/abs/2107.02027),
xformers [`BlockDiagonalMask`](https://facebookresearch.github.io/xformers/components/ops.html?highlight=blockdiagonalmask#xformers.ops.fmha.attn_bias.BlockDiagonalMask));
here the diagonal blocks are masked instead, so each query attends only to the
other block. The packed-sequence form, which keeps the self-attention diagonal,
is [the Matrix packed-sequence lemma](?lemma=Matrix.XEqMulSoftmaxSub_MulSub_Add_1Infty_VstackDivSAdd_SMulT_Get_Slice.Le).
The hypothesis is \(k < n\). At \(k = n\) the other block is empty, every visible
key vanishes, and every entry is masked to \(-\infty\). Scaling is absorbed into \(A\).
-/
@[path]
private lemma main
  [NeZero (k : ℕ)]
  {n d_z : ℕ}
-- given
  (k_n : k < n)
  (A : ℝ ^ (n × n))
  (V : ℝ ^ (n × d_z)) :
-- imply
  have : Fact (k + (n - k) = n) := ⟨Nat.add_sub_of_le (Nat.le_of_lt k_n)⟩
  have : Fact (Slice.length ⟨(k : ℤ), (n : ℤ), 1⟩ n = n - k) :=
    ⟨by simp [LengthSlice.eq.SubMin]⟩
  have : Fact (Slice.length ⟨(0 : ℤ), (k : ℤ), 1⟩ n = k) :=
    ⟨by simp [LengthSlice.eq.Min, Nat.min_eq_left (Nat.le_of_lt k_n)]⟩
  let A_h : ℝ ^ (k × n - k) := A[:k, k:].exp
  let A_l : ℝ ^ (n - k × k) := A[k:, :k].exp
  (((A : ℝ* ^ (n × n)) + ((Matrix.vstack
    (Matrix.hstack (0 : ℝ* ^ (k × k)) (𝟙[k, n - k] : ℝ* ^ (k × n - k)))
    (Matrix.hstack (𝟙[n - k, k] : ℝ* ^ (n - k × k)) (0 : ℝ* ^ (n - k × n - k))) :
    ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z))) ≈
    ↑(Matrix.vstack
      (A_h * (V[k:n] : ℝ ^ (n - k × d_z)) / ((A_h.sum₁ : Fin k → ℝ) : Fin 1 → Fin k → ℝ)ᵀ)
      (A_l * (V[:k] : ℝ ^ (k × d_z)) / ((A_l.sum₁ : Fin (n - k) → ℝ) : Fin 1 → Fin (n - k) → ℝ)ᵀ) :
      ℝ ^ (n × d_z)) := by
-- proof
  intro _ _ _ A_h A_l
  let Ξ : Bool ^ (n × n) :=
    [i < n] [j < n] decide ¬((i : ℕ) < k ↔ (j : ℕ) < k)
  have hmask :
    (Matrix.vstack
      (Matrix.hstack (0 : ℝ* ^ (k × k)) (𝟙[k, n - k] : ℝ* ^ (k × n - k)))
      (Matrix.hstack (𝟙[n - k, k] : ℝ* ^ (n - k × k)) (0 : ℝ* ^ (n - k × n - k))) :
      ℝ* ^ (n × n)) = (Ξ : ℝ* ^ (n × n)) := by
    ext i j
    have hnm : k + (n - k) = n := Nat.add_sub_of_le (Nat.le_of_lt k_n)
    have hcast {p p' q q' : ℕ} (hp : p = p') (hq : q = q')
      (M : ℝ* ^ (p × q)) (x : Fin p') (y : Fin q') :
      (cast (congrArg₂ (fun a b => ℝ* ^ (a × b)) hp hq) M) x y =
        M ⟨x, hp ▸ x.isLt⟩ ⟨y, hq ▸ y.isLt⟩ := by
      subst hp
      subst hq
      rfl
    simp only [hcast hnm hnm, Matrix.vstack, Matrix.hstack, Matrix.of_apply, Ξ]
    split_ifs <;> simp_all
  have hΞ : ∀ i : Fin n, ∃ j : Fin n, Ξ[i][j] := by
    intro i
    if hi : (i : ℕ) < k then
      refine ⟨⟨k, k_n⟩, ?_⟩
      change decide ¬((i : ℕ) < k ↔ (k : ℕ) < k) = true
      simp [hi]
    else
      refine ⟨⟨0, Nat.lt_trans (NeZero.pos k) k_n⟩, ?_⟩
      change decide ¬((i : ℕ) < k ↔ (0 : ℕ) < k) = true
      simp [hi, NeZero.pos k]
  let E : ℝ ^ (n × n) := A.exp ⊙ Ξ
  let M : ℝ ^ (n × n) := E / ((E.sum₁ : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  have hsoft :
    ((A : ℝ* ^ (n × n)) + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
      (M : ℝ* ^ (n × n)) := by
    have hbr :
      ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (Ξ : ℝ* ^ (n × n))) * ∞) =
        ((A : ℝ* ^ (n × n)) + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) := by
      ext i j
      change (A : ℝ* ^ (n × n)) i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - (Ξ : ℝ* ^ (n × n))) i j * ∞ =
        (A : ℝ* ^ (n × n)) i j + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞
      simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
      ring
    have hh := XEqSoftmaxSub_Mul_InftyDiv_TSum₁.All_Any_Get A hΞ
    rw [hbr] at hh
    exact hh
  intro i a
  have hmul :
    (((A : ℝ* ^ (n × n)) + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z))) i a ≈ ↑((M * V) i a) := by
    let S : ℝ* ^ (n × n) :=
      (A : ℝ* ^ (n × n)) + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞
    have hleft :
      (S.softmax * (V : ℝ* ^ (n × d_z))) i a =
        ∑ q : Fin n, S.softmax i q * (V q a : ℝ*) := by
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro q _
      congr 1
    have hterm (q : Fin n) :
      S.softmax i q * (V q a : ℝ*) ≈ ↑(M i q * V q a) :=
      (XEqMulS.of.XEq.XEq.Imp_XEqInvS.Imp_XEqInvS
        (fun hinf => absurd hinf (NotInfinite (V q a)))
        (fun hinf => absurd hinf (NotInfinite (M i q)))
        (hsoft i q) (XEq.of.Eq rfl)).trans (XEq.of.Eq rfl)
    have hsumcl :
      (∑ q : Fin n, S.softmax i q * (V q a : ℝ*)) ≈
        ∑ q : Fin n, ↑(M i q * V q a) :=
      XEqSumS.of.All_XEq.OrAll_NotInfinite
        (Or.inl fun q => NotInfinite (M i q * V q a)) hterm
    have hsum_eq :
      (∑ q : Fin n, ((M i q * V q a : ℝ) : ℝ*)) = ((M * V) i a : ℝ*) := by
      rw [Matrix.mul_apply]
      exact (map_sum Hyperreal.coeRingHom.toRingHom
        (fun q : Fin n => M i q * V q a) Finset.univ).symm
    rw [hleft]
    exact hsumcl.trans (XEq.of.Eq hsum_eq)
  have hLHS :
    (((A : ℝ* ^ (n × n)) + ((Matrix.vstack
      (Matrix.hstack (0 : ℝ* ^ (k × k)) (𝟙[k, n - k] : ℝ* ^ (k × n - k)))
      (Matrix.hstack (𝟙[n - k, k] : ℝ* ^ (n - k × k)) (0 : ℝ* ^ (n - k × n - k))) :
      ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z))) i a =
      (((A : ℝ* ^ (n × n)) + ((Ξ : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax * (V : ℝ* ^ (n × d_z))) i a := by
    simp only [hmask]
  rw [hLHS]
  refine hmul.trans (XEq.of.Eq ?_)
  have hl : Slice.length ⟨(0 : ℤ), (k : ℤ), 1⟩ n = k :=
    by simp [LengthSlice.eq.Min, Nat.min_eq_left (Nat.le_of_lt k_n)]
  have ht : Slice.length ⟨(k : ℤ), (n : ℤ), 1⟩ n = n - k :=
    by simp [LengthSlice.eq.SubMin]
  let Vh : ℝ ^ (k × d_z) := Matrix.reindex (finCongr hl) (Equiv.refl (Fin d_z)) (Matrix.of V[:k])
  let Vt : ℝ ^ (n - k × d_z) := (V[k:n] : ℝ ^ (n - k × d_z))
  have hVh : ∀ (x : Fin k) (b : Fin d_z), Vh x b = V ⟨x, by omega⟩ b := by
    intro x b
    simp only [Vh, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.refl_symm, Equiv.refl_apply]
    rw [show ((finCongr hl).symm x : Fin (Slice.length ⟨(0 : ℤ), (k : ℤ), 1⟩ n)) =
        ⟨(x : ℕ), by simp [LengthSlice.eq.Min, Nat.min_eq_left (Nat.le_of_lt k_n)]⟩
      from Fin.ext (by simp [finCongr_symm, finCongr_apply, Fin.val_cast])]
    refine congrArg (fun g : Fin d_z → ℝ => g[b]) ?_
    refine congrArg V ?_
    apply Fin.ext
    simpa [GetElem.fin] using Vector.EqGetIndices.of.Lt_Min.fun
      (n := k) (m := n) (i := (x : ℕ)) (by simp [Nat.min_eq_left (Nat.le_of_lt k_n)])
  have hVt : ∀ (x : Fin (n - k)) (b : Fin d_z), Vt x b = V ⟨k + x, by omega⟩ b := by
    intro x b
    have hre :
      Vt =
        Matrix.reindex (finCongr ht) (Equiv.refl (Fin d_z))
          (let s : ℝ ^ (_ × _) := V[k:n]; s) := by
      unfold Vt
      exact CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq ht
        (let s : ℝ ^ (_ × _) := V[k:n]; s)
    simp only [hre]
    exact congrFun (Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
      (m := n) (n := n) (j := k) (i := (x : ℕ)) (by simp) V) b
  have hAh (x : Fin k) (j : Fin (n - k)) :
    A_h x j = Real.exp (A ⟨x, by omega⟩ ⟨k + j, by omega⟩) :=
    rfl
  have hAl (x : Fin (n - k)) (j : Fin k) :
    A_l x j = Real.exp (A ⟨k + x, by omega⟩ ⟨j, by omega⟩) :=
    rfl
  have hE (p q : Fin n) :
    E p q = if ¬((p : ℕ) < k ↔ (q : ℕ) < k) then Real.exp (A p q) else 0 := by
    simp only [E, Matrix.hadamard_apply, Matrix.exp, Exp.exp, Ξ, Matrix.of_apply]
    if hpq : ¬((p : ℕ) < k ↔ (q : ℕ) < k) then
      simp [hpq]
    else
      simp [hpq]
  have hsumE (p : Fin n) : E.sum₁ p = ∑ q : Fin n, E p q :=
    Matrix.sum₁_apply E p
  have hM (p q : Fin n) : M p q = E p q / E.sum₁ p :=
    rfl
  have hsplit (f : Fin n → ℝ) :
    (∑ j : Fin n, f j) =
      (∑ j : Fin k, f ⟨j, by omega⟩) + ∑ j : Fin (n - k), f ⟨k + j, by omega⟩ := by
    have hcast : k + (n - k) = n := Nat.add_sub_of_le (Nat.le_of_lt k_n)
    let e : (Fin k ⊕ Fin (n - k)) ≃ Fin n :=
      finSumFinEquiv.trans (Fin.castOrderIso hcast)
    rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun x => rfl)]
    rw [Fintype.sum_sum_type]
    congr 1
  have hblock :
    (Matrix.vstack
      (A_h * Vt / ((A_h.sum₁ : Fin k → ℝ) : Fin 1 → Fin k → ℝ)ᵀ)
      (A_l * Vh / ((A_l.sum₁ : Fin (n - k) → ℝ) : Fin 1 → Fin (n - k) → ℝ)ᵀ) :
      ℝ ^ (n × d_z)) =
      Matrix.reindex (finCongr (Nat.add_sub_of_le (Nat.le_of_lt k_n))) (Equiv.refl (Fin d_z))
        (Matrix.vstack
          (A_h * Vt / ((A_h.sum₁ : Fin k → ℝ) : Fin 1 → Fin k → ℝ)ᵀ)
          (A_l * Vh / ((A_l.sum₁ : Fin (n - k) → ℝ) : Fin 1 → Fin (n - k) → ℝ)ᵀ)) := by
    simpa using
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
        (Nat.add_sub_of_le (Nat.le_of_lt k_n))
        (Matrix.vstack
          (A_h * Vt / ((A_h.sum₁ : Fin k → ℝ) : Fin 1 → Fin k → ℝ)ᵀ)
          (A_l * Vh / ((A_l.sum₁ : Fin (n - k) → ℝ) : Fin 1 → Fin (n - k) → ℝ)ᵀ))
  have hVpre : (V[:k] : ℝ ^ (k × d_z)) = Vh := by
    unfold Vh
    exact CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hl (Matrix.of V[:k])
  apply congrArg (fun x : ℝ => (x : ℝ*))
  have hMV : (M * V) i a = ∑ q : Fin n, M i q * V q a := Matrix.mul_apply
  rw [hMV]
  simp_rw [hM, hsumE]
  dsimp only at hVpre hblock
  rw [hVpre]
  if hi : (i : ℕ) < k then
    have hEleft (j : Fin k) : E i ⟨j, by omega⟩ = 0 := by
      have hiff : (i : ℕ) < k ↔ (j : ℕ) < k := iff_of_true hi j.isLt
      simp [hE, hiff]
    have hEtail (j : Fin (n - k)) :
      E i ⟨k + j, by omega⟩ = A_h ⟨i, hi⟩ j := by
      have hne : ¬((i : ℕ) < k ↔ (k + j : ℕ) < k) := by
        intro hiff
        exact absurd (hiff.mp hi) (by omega)
      rw [hE, ite_eq_left hne, hAh]
    have hden :
      (∑ q : Fin n, E i q) = A_h.sum₁ ⟨i, hi⟩ := by
      rw [hsplit (fun q => E i q), Matrix.sum₁_apply]
      simp_rw [hEleft, hEtail]
      simp
    have hnum :
      (∑ q : Fin n, E i q * V q a) = (A_h * Vt) ⟨i, hi⟩ a := by
      rw [hsplit (fun q => E i q * V q a), Matrix.mul_apply]
      simp_rw [hEleft, hEtail, hVt]
      simp
    rw [hblock]
    change (∑ q : Fin n, E i q / (∑ j : Fin n, E i j) * V q a) =
      ((Matrix.vstack
        (A_h * Vt / ((A_h.sum₁ : Fin k → ℝ) : Fin 1 → Fin k → ℝ)ᵀ)
        (A_l * Vh / ((A_l.sum₁ : Fin (n - k) → ℝ) : Fin 1 → Fin (n - k) → ℝ)ᵀ) :
        ℝ ^ (k + (n - k) × d_z)).reindex
          (finCongr (Nat.add_sub_of_le (Nat.le_of_lt k_n))) (Equiv.refl (Fin d_z))) i a
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [show ((finCongr (Nat.add_sub_of_le (Nat.le_of_lt k_n))).symm i : Fin (k + (n - k))) =
        ⟨i, by omega⟩ from Fin.ext (by simp [finCongr_symm, finCongr_apply, Fin.val_cast])]
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_left hi]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hnum, hden]
    rfl
  else
    have hge : k ≤ (i : ℕ) := not_lt.mp hi
    have hEleft (j : Fin k) :
      E i ⟨j, by omega⟩ = A_l ⟨i - k, by omega⟩ j := by
      have hne : ¬((i : ℕ) < k ↔ (j : ℕ) < k) := by
        intro hiff
        exact hi (hiff.mpr j.isLt)
      have hi_eq : (⟨k + ((i : ℕ) - k), by omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_of_le hge)
      rw [hE, ite_eq_left hne, hAl, hi_eq]
    have hEtail (j : Fin (n - k)) : E i ⟨k + j, by omega⟩ = 0 := by
      have hiff : (i : ℕ) < k ↔ (k + j : ℕ) < k := iff_of_false hi (by omega)
      simp [hE, hiff]
    have hden :
      (∑ q : Fin n, E i q) = A_l.sum₁ ⟨i - k, by omega⟩ := by
      rw [hsplit (fun q => E i q), Matrix.sum₁_apply]
      simp_rw [hEleft, hEtail]
      simp
    have hnum :
      (∑ q : Fin n, E i q * V q a) = (A_l * Vh) ⟨i - k, by omega⟩ a := by
      rw [hsplit (fun q => E i q * V q a), Matrix.mul_apply]
      simp_rw [hEleft, hEtail, hVh]
      simp
    rw [hblock]
    change (∑ q : Fin n, E i q / (∑ j : Fin n, E i j) * V q a) =
      ((Matrix.vstack
        (A_h * Vt / ((A_h.sum₁ : Fin k → ℝ) : Fin 1 → Fin k → ℝ)ᵀ)
        (A_l * Vh / ((A_l.sum₁ : Fin (n - k) → ℝ) : Fin 1 → Fin (n - k) → ℝ)ᵀ) :
        ℝ ^ (k + (n - k) × d_z)).reindex
          (finCongr (Nat.add_sub_of_le (Nat.le_of_lt k_n))) (Equiv.refl (Fin d_z))) i a
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply]
    rw [show ((finCongr (Nat.add_sub_of_le (Nat.le_of_lt k_n))).symm i : Fin (k + (n - k))) =
        ⟨i, by omega⟩ from Fin.ext (by simp [finCongr_symm, finCongr_apply, Fin.val_cast])]
    simp only [Matrix.vstack, Matrix.of_apply, dite_eq_right hi]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, hnum, hden]
    rfl


-- created on 2022-02-20
-- updated on 2026-12-28
