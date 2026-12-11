import Def.Data.Tensor.Unsqueeze


@[path]
private lemma main
  {A B : Tensor α s}

-- given
  (h : A = B)
  (d : ℕ) :
-- imply
  A.unsqueeze d = B.unsqueeze d := by
-- proof
  subst h
  simp

@[path]
private lemma ndarray
  {A B : NDArray α s}

-- given
  (h : A = B)
  (d : ℕ) :
-- imply
  A.unsqueeze d = B.unsqueeze d := by
-- proof
  subst h
  simp


-- created on 2026-01-10
-- updated on 2026-12-11
