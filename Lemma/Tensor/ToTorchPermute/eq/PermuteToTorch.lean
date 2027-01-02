import Def.Tensor.Tensor_Permute.Int.FinLength
import Lemma.Tensor.DataCast.as.Data.of.Eq
import Lemma.Vector.GetCast.eq.Get.of.Eq
open Tensor Vector


private lemma flatL
  {m : ℕ}
-- given
  (v : Fin m → α) :
-- imply
  v ≍ (Function.flatten fun _ : Fin 1 => v) := by
-- proof
  have e := Nat.one_mul m
  refine HEq.trans ?_ (cast_heq (congrArg (fun n => Fin n → α) e) _)
  apply heq_of_eq
  funext i
  rw [GetCast.eq.Get.of.Eq.fun e]
  apply congrArg v
  apply Fin.ext
  simp [finProdFinEquiv, Nat.mod_eq_of_lt i.isLt]

private lemma flatR
  {m : ℕ}
-- given
  (v : Fin m → α) :
-- imply
  v ≍ (Function.flatten fun i => fun _ : Fin 1 => v[i]) := by
-- proof
  have e := Nat.mul_one m
  refine HEq.trans ?_ (cast_heq (congrArg (fun n => Fin n → α) e) _)
  apply heq_of_eq
  funext i
  rw [GetCast.eq.Get.of.Eq.fun e]
  apply congrArg v
  apply Fin.ext
  simp [finProdFinEquiv]

private lemma map_tail
  {s : List ℕ}
-- given
  (x : Fin s.prod → α)
  (n : ℕ)
  (f : α → β) :
-- imply
  (f ∘ x).permuteTail n = f ∘ x.permuteTail n := by
-- proof
  have hc {a b : ℕ} (h : a = b) (u : Fin a → α) :
    f ∘ cast (congrArg (fun n => Fin n → α) h) u =
      cast (congrArg (fun n => Fin n → β) h) (f ∘ u) := by subst b; rfl
  unfold Function.permuteTail
  dsimp only
  rw [hc List.prod_append.symm]
  congr 1
  funext i
  simp only [Function.flatten, Function.map, Function.comp_apply, Function.rotate]
  have hr {t : List ℕ} (v : Fin t.prod → α) (k : ℕ) (j : Fin (t.rotate k).prod) :
    (f ∘ v).rotate k j = f (v.rotate k j) := by
    change _ = (f ∘ v.rotate k) j
    unfold Function.rotate
    rw [hc (by simp [List.rotate] : (t.drop (k % t.length)).prod * (t.take (k % t.length)).prod = (t.rotate k).prod)]
    rfl
  exact hr (x.splitAt (s.length - n) (finProdFinEquiv.symm i).1) _ _

private lemma permute_data
  {s : List ℕ}
-- given
  (X : NDArray α s)
  (i : Fin s.length)
  (d : ℤ) :
-- imply
  (X.permute i d).data = X.data.permute i d := by
-- proof
  cases d with
  | ofNat n =>
    cases n with
    | zero =>
      simp only [NDArray.permute, Function.permute]
      apply DataCast.eq.Cast_Data.of.Eq.ndarray
      simp [List.EqPermute]
    | succ n =>
      simp only [NDArray.permute, Function.permute]
      split
      ·
        rename_i hi
        rw [DataCast.eq.Cast_Data.of.Eq.ndarray (List.Permute.eq.AppendRotateTake___Drop.of.EqVal_0 hi (n + 1)).symm]
        apply eq_of_heq
        refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
        rw [hi]
        have h0 : X.data.splitAt 0 = fun _ : Fin 1 => X.data := by
          funext p k
          apply congrArg X.data
          apply Fin.ext
          simp [show p.val = 0 from congrArg Fin.val (Subsingleton.elim (α := Fin 1) p 0)]
        rw [h0]
        simp only [NDArray.permuteHead, Function.permuteHead, NDArray.rotate, Function.rotate, _root_.cast_cast]
        apply flatL
      · simp only [NDArray.permuteHead, Function.permuteHead, NDArray.rotate, Function.rotate, _root_.cast_cast]
  | negSucc n =>
    simp only [NDArray.permute, Function.permute]
    split
    ·
      rename_i hi
      rw [DataCast.eq.Cast_Data.of.Eq.ndarray (List.Permute.eq.AppendTake_Sub_Add_1Rotate_SubMin_Length.EqVal_SubLength_1 hi (n + 1)).symm]
      apply eq_of_heq
      refine (cast_heq _ _).trans (HEq.trans ?_ (cast_heq _ _).symm)
      rw [show i.val + 1 = s.length by omega]
      have ht (l r : List ℕ) (hl : l = s) (hr : r = []) (u : Fin l.prod → Fin r.prod → α)
        (hu : ∀ j k, u j k = X.data ⟨j.val, by simpa [hl] using j.isLt⟩) :
        (X.permuteTail (n + 2)).data ≍ (u.permuteTail (n + 2)).flatten := by
        subst l r
        have h0 : u = (fun a => fun _ : Fin 1 => a) ∘ X.data := by
          funext j k
          exact hu j k
        erw [h0, map_tail]
        simp only [NDArray.permuteTail, Function.permuteTail, NDArray.rotate, Function.rotate, _root_.cast_cast]
        apply flatR
      apply ht _ _ List.take_length List.drop_length
      intro j k
      apply congrArg X.data
      apply Fin.ext
      have hk := k.isLt
      simp at hk
      simp [hk]
    · simp only [NDArray.permuteTail, Function.permuteTail, NDArray.rotate, Function.rotate, _root_.cast_cast]

/-- Converting row-major data to Torch coordinates preserves a signed axis move. -/
@[path]
private lemma main
  {s : List ℕ} {X : NDArray α s}
-- given
  (i : Fin s.length)
  (d : ℤ) :
-- imply
  ((X.permute i d).toTorch : Torch.Tensor α (s.permute i d)) = X.toTorch.permute i d := by
-- proof
  unfold Torch.Tensor.permute NDArray.toTorch
  rw [permute_data]
  simp [Function.comp_def]


-- created on 2027-01-02
