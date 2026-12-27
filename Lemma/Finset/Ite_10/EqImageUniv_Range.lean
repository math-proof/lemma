import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {x : Fin n → ℕ}
  {i j : Fin n}
-- given
  (h : Finset.univ.image x = Finset.range n) :
-- imply
  (if x i = x j then (1 : ℤ) else 0) = if i = j then 1 else 0 := by
-- proof
  have hinj : x.Injective := by
    intro u v e
    exact Finset.card_image_iff.mp (by rw [h, Finset.card_range, Finset.card_univ, Fintype.card_fin])
      (Finset.mem_coe.mpr (Finset.mem_univ u))
      (Finset.mem_coe.mpr (Finset.mem_univ v)) e
  if hij : i = j then
    rw [ite_eq_left hij, ite_eq_left (congrArg x hij)]
  else
    rw [ite_eq_right hij, ite_eq_right (fun e => hij (hinj e))]


-- created on 2020-10-24
