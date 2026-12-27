import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n i j : ℕ}
  {x : Fin n → ℕ}
  {a b : Fin n}
-- given
  (h : Finset.univ.image x = Finset.range n)
  (h_a : x a = i)
  (h_b : x b = j) :
-- imply
  (if a = b then (1 : ℤ) else 0) = if i = j then 1 else 0 := by
-- proof
  have hinj : x.Injective := by
    intro u v e
    exact Finset.card_image_iff.mp (by rw [h, Finset.card_range, Finset.card_univ, Fintype.card_fin])
      (Finset.mem_coe.mpr (Finset.mem_univ u))
      (Finset.mem_coe.mpr (Finset.mem_univ v)) e
  subst h_a h_b
  if hab : a = b then
    rw [ite_eq_left hab, ite_eq_left (congrArg x hab)]
  else
    rw [ite_eq_right hab, ite_eq_right (fun e => hab (hinj e))]


-- created on 2020-10-25
