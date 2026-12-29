import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
open Bool


/--
attribute generated:
- [path](?lemma=Tensor.DataSum.as.FlattenMapSplitAtData)
- [comm](?lemma=Tensor.FlattenMapSplitAtData.as.DataSum)
- [cast](?lemma=Tensor.DataSum.eq.Cast_FlattenMapSplitAtData)
-/
@[path, comm, cast]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α s)
  (i : ℕ) :
-- imply
  (X.sum i).data ≃ ((X.data.splitAt i).map fun x => (x.splitAt 1).sum).flatten := by
-- proof
  unfold Tensor.sum
  simp
  apply SEqCast.of.SEq.Eq (by simp; grind)
  rfl

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α s)
  (i : ℕ) :
-- imply
  Function.SEq (X.sum i).data
    ((Function.splitAt X.data i).map fun x =>
      (List.ofFn (Function.splitAt (s := s.drop i) x 1)).sum).flatten := by
-- proof
  have hlen : (s.eraseIdx i).prod = (s.take i).prod * ((s.drop i).drop 1).prod := by
    if h : i < s.length then
      rw [List.eraseIdx_eq_take_drop_succ, List.prod_append_nat, List.drop_drop]
    else
      have hi : s.length ≤ i := Nat.le_of_not_lt h
      rw [List.eraseIdx_of_length_le hi, List.take_of_length_le hi, List.drop_eq_nil_of_le hi]
      simp
  refine ⟨hlen, ?_⟩
  have hgo : ∀ (k : ℕ) (f : Fin k → α),
    NDArray.sum.go k f = (List.ofFn f).sum := by
    intro k
    induction k with
    | zero => intro f; exact NDArray.sum.go.eq_1 f
    | succ k ih =>
      intro f
      rw [NDArray.sum.go.eq_2, List.ofFn_succ, List.sum_cons, ih]
      congr 2
  have hsum_apply {m : ℕ} (rows : List (Fin m → α)) (j : Fin m) :
    rows.sum j = (rows.map (· j)).sum := by
    induction rows with
    | nil => rfl
    | cons row rows ih =>
      simp only [List.sum_cons, Pi.add_apply, List.map_cons, ih]
  have hcast_apply {p q : ℕ} (h : p = q) (f : Fin p → α) (j : Fin q) :
    cast (congrArg (fun k => Fin k → α) h) f j = f[Fin.cast h.symm j] := by
    subst h
    rfl
  have hfun :
    cast (congrArg (fun k => Fin k → α) hlen) (X.sum i).data =
      ((Function.splitAt X.data i).map fun x =>
        (List.ofFn (Function.splitAt (s := s.drop i) x 1)).sum).flatten := by
    funext t
    rw [hcast_apply hlen, NDArray.sum.eq_1]
    if h : i < s.length then
      rw [dite_eq_left h]
      let outer := (s.take i).prod
      let axis := s[i]
      let suffix := (s.drop (i + 1)).prod
      have hp : (s.eraseIdx i).prod = outer * suffix := by
        rw [List.eraseIdx_eq_take_drop_succ, List.prod_append_nat]
      have hsuffix : suffix = ((s.drop i).drop 1).prod := by
        simp [suffix, List.drop_drop]
      let tv := t.val
      have htv : tv < outer * ((s.drop i).drop 1).prod := t.isLt
      if hs : suffix = 0 then
        have ht : tv < outer * suffix := by
          rwa [hsuffix]
        rw [hs, Nat.mul_zero] at ht
        exact (Nat.not_lt_zero _ ht).elim
      else
        dsimp
        rw [dite_eq_right hs]
        let p := tv / suffix
        let suf := tv % suffix
        have hpos : 0 < suffix := Nat.pos_of_ne_zero hs
        have ht : tv < outer * suffix := by
          rwa [hsuffix]
        have hpLt : p < outer :=
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)
        have hsufDrop : suf < ((s.drop i).drop 1).prod := by
          have := Nat.mod_lt tv hpos
          rwa [← hsuffix]
        have hflat :
          Function.flatten
            (Function.map (Function.splitAt X.data i) fun x =>
              (List.ofFn (Function.splitAt (s := s.drop i) x 1)).sum)
            t =
          ((List.ofFn (Function.splitAt (s := s.drop i)
              (Function.splitAt X.data i ⟨p, hpLt⟩) 1)).sum) ⟨suf, hsufDrop⟩ := by
          unfold Function.flatten
          have hidx :
            (finProdFinEquiv (m := (s.take i).prod)
              (n := ((s.drop i).drop 1).prod)).symm t =
            (⟨p, hpLt⟩, ⟨suf, hsufDrop⟩) := by
            apply Prod.ext <;> apply Fin.ext
            · simp [finProdFinEquiv, Fin.divNat, p, tv, suffix]
            · simp [finProdFinEquiv, Fin.modNat, suf, tv, suffix]
          simp [hidx, Function.map]
        rw [hflat, hsum_apply]
        simp only [List.map_ofFn, Function.comp_def]
        rw [hgo]
        apply congrArg List.sum
        have haxis : ((s.drop i).take 1).prod = axis := by
          rw [List.drop_eq_getElem_cons h]
          simp [axis, List.take, List.prod]
        apply List.ext_getElem
        ·
          simp [List.length_ofFn, haxis, axis]
        ·
          intro k hk₁ hk₂
          simp only [List.getElem_ofFn]
          unfold Function.splitAt
          apply congrArg X.data
          apply Fin.ext
          have hdrop : (s.drop i).prod = axis * suffix := by
            rw [List.drop_eq_getElem_cons h, List.prod_cons]
          simp [axis, suffix, p, suf, tv, hsuffix, hdrop]
          ac_rfl
    else
      rw [dite_eq_right h]
      have hi : s.length ≤ i := Nat.le_of_not_lt h
      have hdrop : s.drop i = [] := List.drop_eq_nil_of_le hi
      have htake1 : ((s.drop i).take 1).prod = 1 := by
        rw [hdrop]
        simp
      unfold Function.flatten Function.map Function.splitAt
      dsimp
      have hsing {n : ℕ} (hn : n = 1)
        (g : Fin n → Fin ((s.drop i).drop 1).prod → α) :
        List.ofFn g = [g ⟨0, by simp [hn]⟩] := by
        apply List.ext_getElem
        · simp [hn]
        ·
          intro k hk₁ hk₂
          simp only [List.length_ofFn, hn] at hk₁
          have hk0 : k = 0 := by omega
          subst hk0
          simp
      rw [hsing htake1]
      erw [hsum_apply]
      simp
      apply congrArg (· + (0 : α))
      apply congrArg X.data
      apply Fin.ext
      have hdrop1 : s.drop (i + 1) = [] :=
        List.drop_eq_nil_of_le (Nat.le_succ_of_le hi)
      simp [hdrop, hdrop1]
      omega
  apply HEq.trans (cast_heq (congrArg (fun k => Fin k → α) hlen) (X.sum i).data).symm
  exact heq_of_eq hfun


-- created on 2026-07-22
-- updated on 2026-12-28
