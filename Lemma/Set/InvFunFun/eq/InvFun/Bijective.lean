import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n : ℕ}
  {x : Fin (n + 1) → Fin (n + 1)}
-- given
  (h₀ : x.Bijective)
  (i j : Fin (n + 1)) :
-- imply
  Function.invFun (fun k => x (Equiv.swap (x.invFun i) (x.invFun j) k)) i
    = x.invFun j := by
-- proof
  let ix := x.invFun i
  let jx := x.invFun j
  let y (k : Fin (n + 1)) : Fin (n + 1) := x (Equiv.swap ix jx k)
  have hR : Function.RightInverse x.invFun x := Function.rightInverse_invFun h₀.surjective
  have hy : y jx = i := by
    change x (Equiv.swap ix jx jx) = i
    rw [Equiv.swap_apply_right]
    exact hR i
  have hinj : y.Injective := by
    intro a b hab
    exact (Equiv.swap ix jx).injective (h₀.injective hab)
  have hinv : y.invFun (y jx) = jx := Function.leftInverse_invFun hinj jx
  rw [hy] at hinv
  simpa [y] using hinv


-- created on 2020-10-28
-- updated on 2026-10-26
