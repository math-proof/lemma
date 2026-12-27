import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.List.DropPermute.eq.Drop.of.GtLength_0
import Lemma.List.EqPermutePermute.of.In_Ioo_Length
import Lemma.List.ProdDropTakePermute.eq.Get_0.of.GtLength
import Lemma.List.ProdPermute.eq.Prod
import Lemma.List.TakePermute.eq.TailTake.of.GtLength
import Lemma.Fin.Any_Eq_AddMul.Lt_Mul
import Lemma.Nat.EqDivAddMul.of.Lt
import Lemma.Nat.Eq_Div.Eq_Mod.of.Eq_AddMul
import Lemma.Nat.LtAddMulAddMul.of.Lt.Lt.Lt.Eq
import Lemma.Nat.ToNatSub_Neg.eq.Add1
import Lemma.Tensor.Permute.eq.Ite
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.GetTranspose.eq.Get
import Lemma.Vector.SEq.of.All_EqGetS.Eq
open List Nat Vector Tensor Bool Fin Set
set_option maxHeartbeats 200000


@[path]
private lemma main
  [NeZero d]
  {s : List ℕ}
-- given
  (h : d < s.length - 1)
  (X : Tensor α s) :
-- imply
  (X.permute ⟨0, by grind⟩ d).permute ⟨d, by simp; omega⟩ (-d) ≃ X := by
-- proof
  have h_d := NeZero.pos d
  rw [@Tensor.Permute.eq.Ite (i := ⟨d, by simp; omega⟩) (d := -d)]
  simp
  split_ifs with h_sub h_pos h_eq_d
  repeat omega
  have h_permute := EqPermutePermute.of.In_Ioo_Length (s := s) (i := 0) (j := d) ⟨by omega, by omega⟩
  simp at h_permute
  have h_lt_add_1 := LtAdd.of.Lt_Sub h
  apply SEq.of.SEqDataS.Eq
  ·
    rw [h_permute]
  ·
    have h_toNat := ToNatSub_Neg.eq.Add1 d
    apply SEqCast.of.SEq.Eq
    ·
      rw [MulProdS.eq.ProdAppend]
      rw [h_toNat]
      simp
      rw [EqMin.of.Lt h_lt_add_1]
      simp [Permute__Neg.eq.Append_AppendRotateDropTake]
    ·
      rw [h_toNat]
      unfold Tensor.permuteTail
      apply SEq.of.All_EqGetS.Eq
      ·
        have h_drop := DropPermute.eq.Drop.of.GtLength_0 (s := s) (by omega)
        intro t
        have h_t := t.isLt
        let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
        have h_q := q.isLt
        have h_r := r.isLt
        simp [GetFlatten.eq.Get.of.Eq_AddMul h_qr]
        simp [GetElem.getElem]
        rw [GetCast.eq.Get.of.Eq.fin]
        ·
          simp only [ProdAppend.eq.MulProdS] at h_q
          let ⟨z, q₀, h_zq₀⟩ := Any_Eq_AddMul.Lt_Mul h_q
          have h_z := z.isLt
          simp [Add.comm (a := 1)] at h_z
          have h_q₀ := q₀.isLt
          simp only [Rotate.eq.AppendDrop__Take] at h_q₀
          have := h_q₀
          simp only [ProdAppend.eq.MulProdS] at h_q₀
          rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_zq₀]
          simp
          unfold Tensor.rotate
          repeat rw [GetCast.eq.Get.of.Eq.fin]
          ·
            let ⟨q', r', h_q'r'⟩ := Any_Eq_AddMul.Lt_Mul h_q₀
            simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_q'r']
            rw [GetTranspose.eq.Get.fin]
            repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
            rw [@Tensor.Permute.eq.Ite (i := ⟨0, by omega⟩) (d := d)]
            simp
            split_ifs
            unfold Tensor.permuteHead
            rw [DataCast.eq.Cast_Data.of.Eq]
            ·
              simp [h_z]
              have h_q' := q'.isLt
              have h_r' := r'.isLt
              simp [Add.comm (a := 1)] at h_q' h_r'
              let Y₀ := s.permute ⟨0, by grind⟩ d
              have h_idx : (1 + d) ⊓ s.length - 1 = d := by omega
              have h_add : 1 + d = d + 1 := by omega
              have h_qbound : (((Y₀.take (1 + d)).drop ((1 + d) ⊓ s.length - 1)).prod) = ((Y₀.take (d + 1)).drop d).prod := by
                rw [h_idx, h_add]
              have h_rbound : (((Y₀.take (1 + d)).take ((1 + d) ⊓ s.length - 1)).prod) = ((Y₀.take (d + 1)).take d).prod := by
                rw [h_idx, h_add]
              rw [h_qbound] at h_q'
              rw [h_rbound] at h_r'
              have h_permute := Permute.eq.AppendRotateTake___Drop.of.EqVal_0 (s := s) (i := ⟨0, by omega⟩) (by simp) d
              rw [GetCast.eq.Get.of.Eq.fin]
              ·
                unfold Tensor.rotate
                simp [EqMin.of.Lt h_lt_add_1]
                have hY₀_append : Y₀ = (s.take (d + 1)).rotate 1 ++ s.drop (d + 1) :=
                  h_permute
                have hWsplit : ((Y₀.take (d + 1)).take d).prod * ((Y₀.take (d + 1)).drop d).prod = (Y₀.take (d + 1)).prod :=
                  List.prod_take_mul_prod_drop (Y₀.take (d + 1)) d
                have hYsplit : (Y₀.take (d + 1)).prod * (Y₀.drop (d + 1)).prod = Y₀.prod :=
                  List.prod_take_mul_prod_drop Y₀ (d + 1)
                have hYprod : Y₀.prod = ((s.take (d + 1)).rotate 1).prod * (s.drop (d + 1)).prod := by
                  rw [hY₀_append, List.prod_append]
                have h_outer : ((s.take (d + 1)).rotate 1).prod * (s.drop (d + 1)).prod = ((Y₀.take (d + 1)).take d).prod * ((Y₀.take (d + 1)).drop d).prod * (Y₀.drop (d + 1)).prod := by
                  rw [← hYprod, ← hYsplit, ← hWsplit]
                have h_lt : (r' * (((s.permute ⟨0, by grind⟩ d).take (d + 1)).drop d).prod + q') * ((s.permute ⟨0, by grind⟩ d).drop (d + 1)).prod + r < ((s.take (d + 1)).rotate 1).prod * (s.drop (d + 1)).prod :=
                  LtAddMulAddMul.of.Lt.Lt.Lt.Eq h_outer h_r' h_q' h_r
                let ⟨qₚ, rₚ, h_qₚrₚ⟩ := Any_Eq_AddMul.Lt_Mul h_lt
                let ⟨h_qₚ_div, _⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₚrₚ
                simp [h_drop] at h_qₚ_div
                rw [EqDivAddMul.of.Lt (by grind)] at h_qₚ_div
                rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₚrₚ]
                have h_qₚ := qₚ.isLt
                rw [GetCast.eq.Get.of.Eq.fin]
                ·
                  simp only [Rotate.eq.AppendDrop__Take, ProdAppend.eq.MulProdS] at h_qₚ
                  let ⟨qₜ, rₜ, h_qₜrₜ⟩ := Any_Eq_AddMul.Lt_Mul h_qₚ
                  let ⟨h_qₜ_div, h_rₜ_mod⟩ := Eq_Div.Eq_Mod.of.Eq_AddMul h_qₜrₜ
                  have h_1_lt : 1 < d + 1 := by omega
                  simp [EqMin.of.Lt h_lt_add_1, EqMod.of.Lt h_1_lt] at h_qₜ_div h_rₜ_mod
                  rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qₜrₜ]
                  rw [GetTranspose.eq.Get.fin]
                  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
                  simp [EqMin.of.Lt h_lt_add_1, EqMod.of.Lt h_1_lt]
                  apply congrArg
                  simp [h_z] at h_zq₀
                  simp [h_qr, h_zq₀, h_q'r']
                  have h_qₚrₚ : (r : ℕ) = (rₚ : ℕ) := by
                    have hD : ((s.permute ⟨0, by grind⟩ d).drop (d + 1)).prod = (s.drop (d + 1)).prod := by
                      rw [h_drop d]
                    have hmul : (↑r' * (((s.permute ⟨0, by grind⟩ d).take (d + 1)).drop d).prod + ↑q') * ((s.permute ⟨0, by grind⟩ d).drop (d + 1)).prod = ↑qₚ * (s.drop (d + 1)).prod := by
                      rw [h_qₚ_div, hD]
                    rw [hmul] at h_qₚrₚ
                    exact Nat.add_left_cancel h_qₚrₚ
                  ·
                    simp [h_qₚrₚ]
                    simp [EqMin.of.Lt h_lt_add_1]
                    simp [h_drop]
                    left
                    rw [ProdDropTakePermute.eq.Get_0.of.GtLength (by omega)] at h_qₚ_div
                    simp [h_qₜ_div, h_rₜ_mod, h_qₚ_div]
                    rw [ProdDropTakePermute.eq.Get_0.of.GtLength (by omega)] at h_q'
                    simp [EqDivAddMul.of.Lt h_q', EqMod.of.Lt h_q']
                    left
                    rw [TakeTake.eq.Take.of.Ge (by omega)]
                    rw [TakePermute.eq.TailTake.of.GtLength (by omega)]
                ·
                  simp [Rotate.eq.AppendDrop__Take]
              ·
                simp [Permute.eq.Append_AppendRotateTakeDrop]
            ·
              simp [Permute.eq.Append_AppendRotateTakeDrop]
          ·
            rw [MulProdS.eq.ProdAppend]
          ·
            rw [Rotate.eq.AppendDrop__Take]
        ·
          rw [MulProdS.eq.ProdAppend]
      ·
        rw [MulProdS.eq.ProdAppend]
        apply congrArg
        rw [Permute__Neg.eq.Append_AppendRotateDropTake] at h_permute
        simp at h_permute
        let Y₁ := s.permute ⟨0, by grind⟩ d
        let S₁ := Y₁.take (d + 1)
        have hY₁len : Y₁.length = s.length := by
          simp [Y₁, List.length_permute]
        have hS₁len : S₁.length = d + 1 := by
          dsimp only [S₁]
          rw [List.length_take, hY₁len]
          exact Nat.min_eq_left (by omega)
        have h_final_L : S₁.length - (1 + d) = 0 := by
          rw [hS₁len]
          omega
        have h_final_R : (1 + d) ⊓ S₁.length - 1 = d := by
          rw [hS₁len]
          omega
        rw [h_final_L, h_final_R]
        simp
        exact h_permute

@[path]
private lemma ndarray
  [NeZero d]
  {s : List ℕ}
-- given
  (h : d < s.length - 1)
  (X : NDArray α s) :
-- imply
  (X.permute ⟨0, by omega⟩ d).permute ⟨d, by simp; omega⟩ (-d) ≃ X := by
-- proof
  have h_d := NeZero.pos d
  have h_i : s.length > 0 := by omega
  rw [Tensor.Permute.eq.Ite.ndarray (X.permute ⟨0, by omega⟩ d) ⟨d, by simp; omega⟩ (-d)]
  simp
  have h_permute := EqPermutePermute.of.In_Ioo_Length (s := s) (i := 0) (j := d) ⟨by omega, by omega⟩
  simp at h_permute
  have h_toNatSub := Cast.eq.OfNat (α := ℤ) 1 ▸ ToNatSub_Neg.eq.Add 1 d
  split_ifs
  repeat omega
  apply SEq.of.SEqDataS.Eq.ndarray h_permute
  unfold NDArray.permuteTail Function.map
  simp
  have hcastEval {m p : ℕ} (h : m = p) (v : Fin m → α) (j : Fin p) := by
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v j
  have hcastNdEval {m₁ m₂ : List ℕ} (hsh : m₁ = m₂)
    {hEq : NDArray α m₁ = NDArray α m₂} (X : NDArray α m₁) :
    (cast hEq X).data =
      cast (congrArg (fun sh : List ℕ => Fin sh.prod → α) hsh) X.data := by
    subst hsh
    have hEq_rfl : hEq = rfl := Subsingleton.elim hEq rfl
    rw [hEq_rfl]
    rfl
  have split_apply : ∀ {S : List ℕ} {dd : ℕ} (v : Fin S.prod → α)
    (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
      have h_lt : ii.val * (S.drop dd).prod + jj.val < S.prod := by
        rw [← List.prod_take_mul_prod_drop S dd]
        exact AddMul.lt.Mul ii jj
      Function.splitAt v dd ii jj =
        v ⟨ii.val * (S.drop dd).prod + jj.val, h_lt⟩ := by
    intro S dd v ii jj h_lt
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  have flatten_at : ∀ {m n : ℕ} (v : Fin m → Fin n → α) (idx : Fin (m * n))
    (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val),
      Function.flatten v idx = v q r := by
    intro m n v idx q r h
    have h_k : idx = finProdFinEquiv (q, r) := by
      apply Fin.ext
      simp [h, Nat.mul_comm, Nat.add_comm]
    simp [h_k, Function.flatten, Equiv.symm_apply_apply]
  have h_n :
    ((s.permute ⟨0, h_i⟩ (d : ℤ)).permute ⟨d, by simp; omega⟩ (-d)).prod =
        s.prod :=
    congrArg List.prod h_permute
  refine Vector.SEq.of.All_EqGetS.Eq.fun (h_n := h_n) ?_
  intro t
  let Y := s.permute ⟨0, by omega⟩ d
  let k := d + 1
  let P := (Y.take k).prod
  let Q := (Y.drop k).prod
  have hYlen : Y.length = s.length := by
    simp [Y, List.length_permute]
  have h_j : d < Y.length := by
    rw [hYlen]
    omega
  have hYprod : Y.prod = P * Q := by
    rw [← List.prod_append, List.take_append_drop]
  have hfinalprod :
    (Y.permute ⟨d, h_j⟩ (-d)).prod = P * Q := by
    rw [ProdPermute.eq.Prod, hYprod]
  have h_t' : t.val < P * Q := hfinalprod ▸ t.isLt
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t'
  have h_q := q.isLt
  have h_r := r.isLt
  set n : ℕ := ((1 : ℤ) - -(d : ℤ)).toNat with hn
  have hnat : n = 1 + d := h_toNatSub
  have hkmin : k ⊓ s.length = k := by omega
  have hK : k ⊓ s.length - n = 0 := by
    rw [hkmin, hnat]
    omega
  have hR : n ⊓ (k ⊓ s.length) - 1 = d := by
    rw [hkmin, hnat]
    omega
  have h_takei : (Y.take k).take 0 = Y.take 0 := by
    rw [List.take_take]
    simp
  have h_split :
    (Y.take 0).prod * ((Y.take k).drop 0).prod = (Y.take k).prod := by
    have h_split0 := congrArg List.prod (List.take_append_drop 0 (Y.take k))
    rw [h_takei] at h_split0
    simpa only [List.prod_append] using h_split0
  let L := (Y.take k).length - ((1 : ℤ) - -(d : ℤ)).toNat
  let R := ((1 : ℤ) - -(d : ℤ)).toNat ⊓ (Y.take k).length - 1
  let A := (Y.take k).take L
  let B := ((Y.take k).drop L).rotate R
  let M := (A ++ B).prod
  have h_len : (Y.take k).length = k := by
    simp [Y, List.length_take, hYlen, hkmin]
  have hK' : L = 0 := by
    dsimp only [L]
    rwa [h_len, ← hn, ← hkmin]
  have hR' : R = d := by
    dsimp only [R]
    rwa [h_len, ← hn, ← hkmin]
  have h_prefix_prod : M = P := by
    dsimp only [M, A, B]
    rw [List.prod_append, hK', hR', ProdRotate.eq.Prod, h_takei, h_split]
  have h_outer_prod : M * Q = (Y.permute ⟨d, h_j⟩ (-d)).prod :=
    h_prefix_prod ▸ hfinalprod.symm
  simp [GetElem.getElem]
  erw [hcastEval]
  case h =>
    exact h_outer_prod
  let q' : Fin M := Fin.cast h_prefix_prod.symm q
  let idx : Fin (M * Q) := Fin.cast h_outer_prod.symm t
  have h_idx : idx.val = q'.val * Q + r.val := by
    have ht : idx.val = t.val := rfl
    have hq : q'.val = q.val := rfl
    rwa [ht, hq]
  erw [flatten_at _ idx q' r h_idx]
  have h_inner_prod : A.prod * B.prod = M := by
    simp [M, A, B, List.prod_append]
  have hcastFunQ {m p : ℕ} (h : m = p) (v : Fin m → (Fin Q → α)) :
    cast (congrArg (fun n => Fin n → (Fin Q → α)) h) v =
        v ∘ Fin.cast h.symm := by
    funext j
    simp only [Function.comp_apply]
    simpa only [GetElem.fin] using GetCast.eq.Get.of.Eq.fun h v j
  erw [hcastFunQ]
  case h =>
    exact h_inner_prod
  simp only [Function.comp_apply]
  have flatten_atQ {m n : ℕ}
    (v : Fin m → Fin n → (Fin Q → α)) (idx : Fin (m * n))
      (q : Fin m) (r : Fin n) (h : idx.val = q.val * n + r.val) :
      Function.flatten v idx = v q r := by
    have h_k : idx = finProdFinEquiv (q, r) := by
      apply Fin.ext
      simp [finProdFinEquiv, h, Nat.mul_comm, Nat.add_comm]
    rw [h_k]
    simp [Function.flatten, Equiv.symm_apply_apply]
  have uniq_mul_add :
    ∀ {n a b r₁ r₂ : ℕ}, r₁ < n → r₂ < n →
        a * n + r₁ = b * n + r₂ → a = b ∧ r₁ = r₂ := by
    intro n a b r₁ r₂ h₁ h₂ h
    have hm₁ : (a * n + r₁) % n = r₁ := by
      simp [Nat.mod_eq_of_lt h₁]
    have hm₂ : (b * n + r₂) % n = r₂ := by
      simp [Nat.mod_eq_of_lt h₂]
    have hr : r₁ = r₂ := by rw [← hm₁, h, hm₂]
    subst hr
    exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h), rfl⟩
  have transport_first :
    ∀ {Q T V W r rX qK qX qE rE : ℕ},
        Q = T → V = W * T → rX = qE * T + rE →
        qK * Q + r = qX * V + rX →
        qK * T + r = (qX * W + qE) * T + rE := by
    intro Q T V W r rX qK qX qE rE hQ hV hrX h
    subst Q
    subst V
    rw [hrX] at h
    simpa only [Nat.mul_assoc, Nat.add_mul, Nat.add_assoc] using h
  have transport_second :
    ∀ {C W qa j qK qX qE : ℕ},
        C = W → qK = qa * C + j → qK = qX * W + qE →
        qa * W + j = qX * W + qE := by
    intro C W qa j qK qX qE hC hqK huniq
    subst C
    exact hqK.symm.trans huniq
  have transport_third :
    ∀ {D E j qd qe qE qe1 re1 : ℕ},
        D = E → j = qd * D + qe → j = qE →
        qE = qe1 * E + re1 →
        qd * E + qe = qe1 * E + re1 := by
    intro D E j qd qe qE qe1 re1 hD hj hjqE hqE
    subst D
    exact hj.symm.trans (hjqE.trans hqE)
  have final_arith :
    ∀ {t q Q r qa B qb qe E qd E1 D1 T qX re1 qe1 rE U : ℕ},
        t = q * Q + r →
        q = qa * B + qb →
        qb = qe * E + qd →
        B = E1 * D1 →
        E = D1 →
        Q = T →
        qa = qX →
        qe = re1 →
        qd = qe1 →
        r = rE →
        U = E1 * D1 * T →
        qX * U + ((re1 * D1 + qe1) * T + rE) = t := by
    intro t q Q r qa B qb qe E qd E1 D1 T qX re1 qe1 rE U
      ht hq hqb hB hE hQ hqa hqe hqd hr hU
    subst t
    subst q
    subst qb
    subst B
    subst E
    subst Q
    subst qa
    subst qe
    subst qd
    subst r
    subst U
    ring
  let q0 : Fin (A.prod * B.prod) := Fin.cast h_inner_prod.symm q'
  let ⟨qa, qb, h_qab⟩ := Any_Eq_AddMul.Lt_Mul q0.isLt
  erw [flatten_atQ _ q0 qa qb h_qab]
  simp only [NDArray.rotate]
  erw [hcastFunQ]
  case h =>
    simp [Rotate.eq.AppendDrop__Take, List.prod_append]
  simp only [Function.comp_apply]
  erw [hcastFunQ]
  case h =>
    simp [List.prod_append]
  simp only [Function.comp_apply]
  have hNraw : ((1 : ℤ) - -(d : ℤ)).toNat = 1 + d := by
    simpa [n] using h_toNatSub
  have hLraw :
    (Y.take k).length - ((1 : ℤ) - -(d : ℤ)).toNat = 0 := by
    rw [h_len, hNraw]
    omega
  have hRraw :
    ((1 : ℤ) - -(d : ℤ)).toNat ⊓ (Y.take k).length - 1 = d := by
    rw [h_len, hNraw]
    omega
  have hC0len :
    ((Y.take k).drop
        ((Y.take k).length - ((1 : ℤ) - -(d : ℤ)).toNat)).length = d + 1 := by
    rw [List.length_drop, hLraw]
    omega
  have hkmodraw :
    (((1 : ℤ) - -(d : ℤ)).toNat ⊓ (Y.take k).length - 1) %
      ((Y.take k).drop
        ((Y.take k).length - ((1 : ℤ) - -(d : ℤ)).toNat)).length = d := by
    rw [hRraw, hC0len]
    exact Nat.mod_eq_of_lt (by omega)
  let C0 := (Y.take k).drop L
  let k0 := R % C0.length
  let D := C0.drop k0
  let E := C0.take k0
  have hDEprod : B.prod = D.prod * E.prod := by
    dsimp only [B, C0, k0, D, E]
    rw [Rotate.eq.AppendDrop__Take, List.prod_append]
  have h_qb_lt : qb.val < D.prod * E.prod := hDEprod ▸ qb.isLt
  let ⟨qe, qd, h_qed⟩ := Any_Eq_AddMul.Lt_Mul h_qb_lt
  let idx2 : Fin (D.prod * E.prod) := Fin.cast hDEprod qb
  have h_idx2 : idx2.val = qb.val := rfl
  erw [flatten_atQ _ idx2 qe qd (by rwa [h_idx2])]
  have split_applyβ :
    ∀ {β : Type _} {S : List ℕ} {dd : ℕ} (v : Fin S.prod → β)
      (ii : Fin (S.take dd).prod) (jj : Fin (S.drop dd).prod),
      Function.splitAt v dd ii jj =
        v ⟨ii.val * (S.drop dd).prod + jj.val, by rw [← List.prod_take_mul_prod_drop S dd]; exact AddMul.lt.Mul ii jj⟩ := by
    intro β S dd v ii jj
    exact GetSplitAt.eq.Get_AddMul_ProdDrop.fun v ii jj
  simp only [Function.transpose]
  let zfun :=
    Function.splitAt
      (Function.splitAt (X.permute ⟨0, h_i⟩ ↑d).data k) L qa
  erw [split_applyβ (v := zfun) qd qe]
  have hC0split : E.prod * D.prod = C0.prod := by
    rw [← List.prod_append, List.take_append_drop]
  let jC0 : Fin C0.prod :=
    ⟨qd.val * D.prod + qe.val, hC0split ▸ AddMul.lt.Mul qd qe⟩
  dsimp only [zfun]
  erw [split_applyβ
    (v := Function.splitAt (X.permute ⟨0, h_i⟩ ↑d).data k)
    (ii := qa) (jj := jC0)]
  erw [split_apply]
  rw [Tensor.Permute.eq.Ite.ndarray X ⟨0, h_i⟩ (d : ℤ)]
  rw [dite_eq_right (show (d : ℤ) ≠ 0 by omega)]
  rw [dite_eq_left (show (0 : ℤ) < (d : ℤ) by omega)]
  rw [dite_eq_left rfl]
  have h_head_size : ((d : ℤ) + 1).toNat = d + 1 := by omega
  let nHead := ((d : ℤ) + 1).toNat
  have h_nHead : nHead = d + 1 := h_head_size
  let U := s
  let V := (U.take nHead).rotate 1 ++ U.drop nHead
  have hYappend : Y = s.take 0 ++ V :=
    Permute.eq.Append_AppendRotateTakeDrop ⟨0, h_i⟩ d
  have h_first_prod : Y.prod = (s.take 0).prod * V.prod := by
    simpa [Y, U, V, h_nHead] using ProdPermute.eq.MulProd_ProdAppend ⟨0, h_i⟩ d
  have hVY : V = Y := by
    rw [hYappend]
    simp
  have h_head_prod : V.prod = Y.prod :=
    congrArg List.prod hVY
  have data_mk : ∀ (sh : List ℕ) (f : Fin sh.prod → α),
      ({ data := f } : NDArray α sh).data = f := fun _ _ => rfl
  have h_AC0 : A.prod * C0.prod = P := by
    dsimp only [A, C0]
    exact List.prod_take_mul_prod_drop (Y.take k) L
  let qK : Fin P :=
    ⟨qa.val * C0.prod + jC0.val, h_AC0 ▸ AddMul.lt.Mul qa jC0⟩
  let idxY : Fin Y.prod :=
    ⟨qK.val * Q + r.val, hYprod ▸ AddMul.lt.Mul qK r⟩
  let z : Fin ((s.take 0).prod * V.prod) := idxY.cast h_first_prod
  have h_zval : z.val = qK.val * Q + r.val := rfl
  let ⟨qX, rX, h_qrX⟩ := Any_Eq_AddMul.Lt_Mul z.isLt
  have hPreProd : (s.take 0).prod = 1 := by simp
  have h_qX_val : qX.val = 0 := by
    have hq : qX.val < (s.take 0).prod := qX.isLt
    omega
  have h_qX_mul : qX.val * V.prod = 0 := by
    rw [h_qX_val]
    simp
  have h_rX_val : rX.val = idxY.val := by
    rwa [← Nat.zero_add rX.val, ← h_qX_mul, ← h_qrX]
  erw [hcastNdEval hVY]
  erw [hcastEval h_head_prod]
  unfold NDArray.permuteHead
  dsimp only
  let W := (U.take nHead).rotate 1
  let T := U.drop nHead
  have hVT : W.prod * T.prod = V.prod := by
    simp [V, W, T, List.prod_append]
  have hUlen : U.length = s.length := by
    simp [U]
  have hWlen : W.length = d + 1 := by
    dsimp only [W]
    rw [List.length_rotate, List.length_take, hUlen, h_nHead]
    exact Nat.min_eq_left (by omega)
  have hYappend2 : Y = s.take 0 ++ W ++ T := by
    rw [hYappend]
    simp [V, W, T]
  have hPreLen : (s.take 0 ++ W).length = k := by
    simp [hWlen, k]
  have hYtakek : Y.take k = s.take 0 ++ W := by
    rw [hYappend2, ← hPreLen, List.take_left]
  have hYdropk : Y.drop k = T := by
    rw [hYappend2, ← hPreLen, List.drop_left]
  have hTakeILen : (s.take 0).length = 0 := by
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt h_i)]
  have hDropPrefix : (s.take 0 ++ W).drop 0 = W := by
    have h := List.drop_left (l₁ := s.take 0) (l₂ := W)
    rwa [hTakeILen] at h
  have hC0W : C0 = W := by
    dsimp only [C0]
    rwa [hYtakek, hK']
  have hQ_T : Q = T.prod := by
    exact congrArg List.prod hYdropk
  have hC0prod : C0.prod = W.prod := by
    rw [hC0W]
  have hInner : W.prod * T.prod = V.prod := hVT
  erw [hcastEval hInner]
  let r2 : Fin (W.prod * T.prod) := Fin.cast hVT.symm rX
  have h_idx_inner :
    Fin.cast hInner.symm (Fin.cast h_head_prod.symm idxY) = r2 := by
    apply Fin.ext
    simp only [Fin.val_cast]
    exact h_rX_val.symm
  rw [h_idx_inner]
  let ⟨qE, rE, h_qErE⟩ := Any_Eq_AddMul.Lt_Mul r2.isLt
  erw [flatten_at _ r2 qE rE h_qErE]
  simp only [NDArray.rotate]
  let S1 := U.take nHead
  let k1 := 1 % S1.length
  let D1 := S1.drop k1
  let E1 := S1.take k1
  have hS1len : S1.length = d + 1 := by
    dsimp only [S1]
    rw [List.length_take, hUlen, h_nHead]
    exact Nat.min_eq_left (by omega)
  have hdpos : 0 < d := NeZero.pos d
  have hOneLt : 1 < d + 1 := Nat.succ_lt_succ hdpos
  have hk1 : k1 = 1 := by
    dsimp only [k1]
    rw [hS1len]
    exact Nat.mod_eq_of_lt hOneLt
  have hRotProd : D1.prod * E1.prod = W.prod := by
    dsimp only [D1, E1, W, k1]
    rw [Rotate.eq.AppendDrop__Take, List.prod_append]
  have hcastFunT {m p : ℕ} (h : m = p) (v : Fin m → (Fin T.prod → α)) :
    cast (congrArg (fun n => Fin n → (Fin T.prod → α)) h) v =
        v ∘ Fin.cast h.symm := by
    funext j
    simpa only [Function.comp_apply, GetElem.fin] using
      GetCast.eq.Get.of.Eq.fun h v j
  have flatten_atT :
    ∀ {m n : ℕ} (v : Fin m → Fin n → (Fin T.prod → α))
      (idx : Fin (m * n)) (q : Fin m) (r : Fin n),
      idx.val = q.val * n + r.val → Function.flatten v idx = v q r := by
    intro m n v idx q r h
    have h_k : idx = finProdFinEquiv (q, r) := by
      apply Fin.ext
      simp [h, Nat.mul_comm, Nat.add_comm]
    rw [h_k]
    simp [Function.flatten, Equiv.symm_apply_apply]
  simp only [_root_.cast_cast]
  erw [hcastFunT]
  case h =>
    exact hRotProd
  simp only [Function.comp_apply]
  let q0 : Fin (D1.prod * E1.prod) := Fin.cast hRotProd.symm qE
  let ⟨qe1, re1, h_qe1re1⟩ := Any_Eq_AddMul.Lt_Mul q0.isLt
  erw [flatten_atT _ q0 qe1 re1 h_qe1re1]
  simp only [Function.transpose]
  erw [split_applyβ
    (v := Function.splitAt X.data nHead)
    (ii := re1) (jj := qe1)]
  repeat erw [split_apply]
  have hk0 : k0 = d := hkmodraw
  have hD1len : D1.length = d := by
    dsimp only [D1]
    rw [List.length_drop, hS1len, hk1]
    exact Nat.add_sub_cancel d 1
  have hW_DE : W = D1 ++ E1 := by
    dsimp only [W, S1, D1, E1, k1]
    exact Rotate.eq.AppendDrop__Take (U.take nHead) 1
  have hD_E1 : D = E1 := by
    dsimp only [D]
    rw [hC0W, hk0, hW_DE]
    simp [hD1len]
  have hE_D1 : E = D1 := by
    dsimp only [E]
    rw [hC0W, hk0, hW_DE]
    simp [hD1len]
  have hDprod : D.prod = E1.prod := by rw [hD_E1]
  have hEprod : E.prod = D1.prod := by rw [hE_D1]
  have hS1append : S1 = E1 ++ D1 := by
    exact (List.take_append_drop k1 S1).symm
  have hUappend : U = S1 ++ T := by
    exact (List.take_append_drop nHead U).symm
  have hUprod : U.prod = E1.prod * D1.prod * T.prod := by
    rw [hUappend, hS1append, List.prod_append, List.prod_append]
  have h1 : qK.val * Q + r.val = qX.val * V.prod + rX.val :=
    h_zval.symm.trans h_qrX
  have h_r2_val : r2.val = rX.val := rfl
  have h_rX_eq : rX.val = qE.val * T.prod + rE.val :=
    h_r2_val ▸ h_qErE
  have h_z_eq :
    qK.val * T.prod + r.val =
        (qX.val * W.prod + qE.val) * T.prod + rE.val :=
    transport_first hQ_T hVT.symm h_rX_eq h1
  have hr_lt_T : r.val < T.prod := hQ_T ▸ r.isLt
  have ⟨h_qK_qE, h_r_re⟩ :=
    uniq_mul_add hr_lt_T rE.isLt h_z_eq
  have h_j_lt_W : jC0.val < W.prod := hC0prod ▸ jC0.isLt
  have hqK_C : qK.val = qa.val * C0.prod + jC0.val := rfl
  have h_eqB :
    qa.val * W.prod + jC0.val = qX.val * W.prod + qE.val :=
    transport_second hC0prod hqK_C h_qK_qE
  have ⟨h_qa_qX, h_j_qE⟩ :=
    uniq_mul_add h_j_lt_W qE.isLt h_eqB
  have h_qe_lt_E1 : qe.val < E1.prod :=
    hDprod ▸ qe.isLt
  have hj_C : jC0.val = qd.val * D.prod + qe.val := rfl
  have h_q0_val : q0.val = qE.val :=
    Fin.val_cast hRotProd.symm qE
  have hqE_C : qE.val = qe1.val * E1.prod + re1.val :=
    h_q0_val.symm.trans h_qe1re1
  have h_eqC :
    qd.val * E1.prod + qe.val = qe1.val * E1.prod + re1.val :=
    transport_third hDprod hj_C h_j_qE hqE_C
  have ⟨h_qd_qe1, h_qe_re1⟩ :=
    uniq_mul_add h_qe_lt_E1 re1.isLt h_eqC
  have h_q_val : q.val = qa.val * B.prod + qb.val := h_qab
  have h_qb_val : qb.val = qe.val * E.prod + qd.val := h_qed
  apply congrArg X.data
  apply Fin.ext
  have h_final :=
    final_arith h_qr h_q_val h_qb_val
      (by rw [hDEprod, hDprod, hEprod]) hEprod hQ_T
      h_qa_qX h_qe_re1 h_qd_qe1 h_r_re hUprod
  simpa only [h_qX_val, Nat.zero_mul, Nat.zero_add] using h_final


-- created on 2025-10-19
-- updated on 2026-12-18
