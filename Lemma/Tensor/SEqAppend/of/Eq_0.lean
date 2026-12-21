import Lemma.Vector.EqHeadSplitAt_0
import Lemma.Vector.Get.of.Eq.Lt
import Lemma.Tensor.DataAppend.as.AppendDataS
import Lemma.Tensor.GetAppend.as.AppendCastS_Get.of.GtLength_0
import Lemma.Tensor.GetAppend.eq.Get
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Eq
open Bool Fin Tensor Vector Set


@[path]
private lemma cons
-- given
  (h : m = 0)
  (X : Tensor α (n :: s))
  (O : Tensor α (m :: s)) :
-- imply
  Tensor.vstack X O ≃ X := by
-- proof
  subst h
  apply SEq.of.All_SEqGetS.Eq.Eq
  ·
    rfl
  ·
    intro i
    have h_i := i.isLt
    conv_rhs at h_i => simp
    simp [GetElem.getElem]
    have := GetAppend.eq.Get.fin X O (i := ⟨i, h_i⟩)
    simp at this
    rw [this]
    rfl
  ·
    aesop

@[path]
private lemma ndarray_cons
-- given
  (h : m = 0)
  (X : NDArray α (n :: s))
  (O : NDArray α (m :: s)) :
-- imply
  NDArray.vstack X O ≃ X := by
-- proof
  subst h
  exact Tensor.SEq.of.All_SEqGetS.Eq.Eq.ndarray (A := NDArray.vstack X O) (B := X) rfl rfl fun i =>
    ⟨rfl, heq_of_eq (Tensor.GetAppend.eq.Get.ndarray X O ⟨i.val, i.isLt⟩)⟩

@[path]
private lemma main
  {X : Tensor α (bz ++ n :: s)}
  {O : Tensor α (bz ++ m :: s)}
-- given
  (h : m = 0) :
-- imply
  X ++ O ≃ X := by
-- proof
  induction bz generalizing s with
  | nil =>
    have h := cons h X O
    have h := SEqDataS.of.SEq h
    rw [DataAppend.eq.Cast_AppendDataS] at h
    have h_eq : n * s.prod + m * s.prod = (n + m) * s.prod := by grind
    have h := SEq.of.SEqCast.Eq h (h := h_eq)
    apply SEq.of.SEqDataS.Eq (by simpa)
    rw [DataAppend.eq.Cast_FlattenMap₂_CastS_SplitAtData]
    simp
    apply SEqCast.of.SEq.Eq (by grind)
    symm
    apply SEq.trans h.symm
    apply SEq.of.All_EqGetS.Eq.fin (by grind)
    intro t
    have h_t := t.isLt
    have h_t : t < 1 * (n * s.prod + m * s.prod) := by
      simp [h_t]
    let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.Lt_Mul h_t
    rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
    fin_cases q
    simp at ⊢ h_qr
    have h_r := Eq_Fin.of.EqVal h_qr.symm
    simp [h_r]
    apply Get.of.Eq.Lt
    rw [Head.eq.Get_0.fin]
    rw [GetMap₂.eq.BFnGetS.fin]
    simp
    repeat erw [EqHeadSplitAt_0]
    rfl
  | cons b bz ih =>
    subst h
    apply SEq.of.All_SEqGetS.Eq.Eq
    ·
      simp
    ·
      intro i
      have h_i := i.isLt
      simp [GetElem.getElem]
      have := GetAppend.eq.Cast_AppendCastS_Get.of.GtLength_0.fin (by grind) X O (i := ⟨i, h_i⟩)
      simp at this
      rw [this]
      specialize ih (X := X.get i) (O := O.get i)
      assumption
    ·
      rfl

@[path]
private lemma ndarray
  {X : NDArray α (bz ++ n :: s)}
  {O : NDArray α (bz ++ m :: s)}
-- given
  (h : m = 0) :
-- imply
  X ++ O ≃ X := by
-- proof
  subst h
  have hsh : bz ++ (n + 0) :: s = bz ++ n :: s := by simp
  have e2 : (bz ++ (n + 0) :: s).prod = (bz ++ n :: s).prod :=
    congrArg List.prod hsh
  have h_out : bz.prod * ((n + 0) * s.prod) = (bz ++ (n + 0) :: s).prod := by
    simp [List.prod_append, List.prod_cons]
  have h_rows : n * s.prod + 0 * s.prod = (n + 0) * s.prod := by rw [Nat.add_mul]
  have hpA : ((bz ++ n :: s).take bz.length).prod = bz.prod := by simp
  have hqA : ((bz ++ n :: s).drop bz.length).prod = n * s.prod := by simp
  refine ⟨hsh, ?_⟩
  apply HEq.trans (cast_heq (congrArg (NDArray α) hsh) (X ++ O)).symm
  apply heq_of_eq
  apply ndarray_data_injective
  have hcast_data {s₁ s₂ : List ℕ} (e : s₁ = s₂) (A : NDArray α s₁) :
    (cast (congrArg (NDArray α) e) A).data =
      cast (congrArg (fun k => Fin k → α) (congrArg List.prod e)) A.data := by
    subst e
    rfl
  have hcast_apply {p q : ℕ} (h : p = q) (f : Fin p → α) (j : Fin q) :
    cast (congrArg (fun k => Fin k → α) h) f j = f (Fin.cast h.symm j) := by
    subst q
    rfl
  have hcast_apply2 {P1 Q1 P2 Q2 : ℕ} (hp : P1 = P2) (hq : Q1 = Q2) (f : Fin P1 → Fin Q1 → α) (i : Fin P2) (j : Fin Q2) :
    cast (show (Fin P1 → Fin Q1 → α) = (Fin P2 → Fin Q2 → α) by rw [hp, hq]) f i j =
      f (Fin.cast hp.symm i) (Fin.cast hq.symm j) := by
    subst hp
    subst hq
    rfl
  rw [hcast_data hsh (X ++ O)]
  simp only [HAppend.hAppend]
  funext j
  rw [hcast_apply e2]
  rw [hcast_apply h_out]
  unfold Function.flatten
  set i0 : Fin (bz.prod * ((n + 0) * s.prod)) :=
    Fin.cast h_out.symm (Fin.cast e2.symm j) with hi0
  set p0 := finProdFinEquiv.symm i0 with hp0
  set q : Fin bz.prod := p0.1 with hq
  set r : Fin ((n + 0) * s.prod) := p0.2 with hr
  dsimp only
  rw [hcast_apply h_rows]
  rw [Fin.append_right_nil (hv := Nat.zero_mul s.prod)]
  dsimp only [Function.comp_apply]
  rw [hcast_apply2 hpA hqA]
  unfold Function.splitAt
  apply congrArg X.data
  apply Fin.ext
  simp only [Fin.val_cast]
  have hequiv : finProdFinEquiv (q, r) = i0 := by
    rw [hq, hr, hp0]
    exact finProdFinEquiv.apply_symm_apply i0
  have hival : i0.val = j.val := by
    rw [hi0]
    simp only [Fin.val_cast]
  have hqr : (finProdFinEquiv (q, r)).val = r.val + (n + 0) * s.prod * q.val := by
    simp [finProdFinEquiv]
  have hkey : r.val + (n + 0) * s.prod * q.val = j.val := by
    rw [← hival, ← hequiv, hqr]
  show r.val + ((bz ++ n :: s).drop bz.length).prod * q.val = j.val
  rwa [hqA]


-- created on 2026-01-13
-- updated on 2026-12-21
