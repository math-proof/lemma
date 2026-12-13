import Lemma.Tensor.GetOfVector.eq.Get
import Lemma.Tensor.GtLength.of.GtLength_0
import Lemma.Tensor.LengthMaskedFill.eq.Length
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.GetMaskedFill.eq.MaskedFillGet.of.GtLength_2)
- [fin](?lemma=Tensor.GetMaskedFill.eq.MaskedFillGet.of.GtLength_2.fin)
- [comm](?lemma=Tensor.MaskedFillGet.eq.GetMaskedFill.of.GtLength_2)
- [fin.comm](?lemma=Tensor.MaskedFillGet.eq.GetMaskedFill.of.GtLength_2.fin)
-/
@[path, fin, comm, fin.comm]
private lemma main
  [Zero α]
-- given
  (h : s.length > 2)
  (X : Tensor α s)
  (d : ℤ)
  (cmp : ℤ → ℤ → Bool)
  (i : Fin s[0]) :
-- imply
  (X.masked_fill d cmp)[i]'(by rw [LengthMaskedFill.eq.Length]; apply GtLength.of.GtLength_0 (by grind)) = (X[i]'(GtLength.of.GtLength_0 (by grind) X i)).masked_fill d cmp := by
-- proof
  match s with
  | [] =>
    grind
  | n :: s =>
    rw [Tensor.masked_fill, dite_eq_left h]
    simp [GetElem.getElem]
    erw [GetOfVector.eq.Get.fin]
    erw [GetMap.eq.UFnGet.fin]
    congr 1

@[path]
private lemma ndarray
  [Zero α]
-- given
  (h : s.length > 2)
  (X : NDArray α s)
  (d : ℤ)
  (cmp : ℤ → ℤ → Bool)
  (i : Fin s[0]) :
-- imply
  (X.masked_fill d cmp)[i]'(by rw [LengthMaskedFill.eq.Length.ndarray]; apply GtLength.of.GtLength_0.ndarray (by grind)) =
    (X[i]'(GtLength.of.GtLength_0.ndarray (by grind) X i)).masked_fill d cmp := by
-- proof
  match s with
  | [] => grind
  | [m] => grind
  | m₀ :: u =>
    apply congrArg NDArray.mk
    funext j
    change Fin u.prod at j
    have hu : u.length ≥ 2 := by simp only [List.length_cons] at h; omega
    obtain ⟨n, m, t, hr⟩ : ∃ n m t, u.reverse = n :: m :: t := by
      match hrev : u.reverse with
      | [] => have := congrArg List.length hrev; simp only [List.length_reverse, List.length_nil] at this; omega
      | [_] => have := congrArg List.length hrev; simp only [List.length_reverse, List.length_singleton] at this; omega
      | n :: m :: t => exact ⟨n, m, t, rfl⟩
    have hP : u.prod = t.prod * (m * n) := by
      have hu' : u = (n :: m :: t).reverse := by
        rw [← hr, List.reverse_reverse]
      rw [hu']
      simp only [List.reverse_cons, List.cons_append, List.prod_append,
        List.prod_cons, List.prod_nil]
      rw [List.prod_reverse]
      ring
    if hn : n = 0 then
      apply Fin.elim0 ((show u.prod = 0 by rw [hP, hn]; ring) ▸ j)
    else if hm : m = 0 then
      apply Fin.elim0 ((show u.prod = 0 by rw [hP, hm]; ring) ▸ j)
    else
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hKmod : i.val * u.prod + j.val = j.val + i.val * t.prod * m * n := by
        have hiP : i.val * u.prod = i.val * (t.prod * (m * n)) := congrArg (i.val * ·) hP
        rw [hiP]; ring
      have hKdiv : i.val * u.prod + j.val = j.val + n * (i.val * t.prod * m) := by
        have hiP : i.val * u.prod = i.val * (t.prod * (m * n)) := congrArg (i.val * ·) hP
        rw [hiP]; ring
      have hmod : (i.val * u.prod + j.val) % n = j.val % n := by
        rw [hKmod, Nat.add_mul_mod_self_right]
      have hdiv : (i.val * u.prod + j.val) / n % m = j.val / n % m := by
        rw [hKdiv, Nat.add_mul_div_left j.val (i.val * t.prod * m) hnpos]
        convert Nat.add_mul_mod_self_left (j.val / n) m (i.val * t.prod) using 3
        ring
      have hltu : ¬u.length < 2 := by omega
      have hltall : ¬u.length + 1 < 2 := by omega
      have hrevall : (m₀ :: u).reverse = u.reverse ++ [m₀] := by
        simp only [List.reverse_cons]
      simp only [NDArray.masked_fill, List.tail_cons, List.length_cons,
        hltu, hltall, hrevall, hr, List.cons_append, List.headD_cons,
        List.drop_succ_cons, List.drop_zero, ite_false]
      rw [hmod, hdiv]
      rfl


-- created on 2026-07-29
-- updated on 2026-12-13
