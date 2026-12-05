module
public import Def.Data.List.List.Basic


@[path]
private lemma main
  {s : List α}
-- given
  (i : Fin s.length)
  (d : ℤ) :
-- imply
  s.permute i d =
    if d < 0 then
      s.take (i - (-d).toNat) ++ s[i]'(i.isLt) :: s.slice (i - (-d).toNat) i ++ s.drop (i + 1)
    else
      s.take i ++ s.slice (i + 1) (i + (d + 1).toNat) ++ s[i]'(i.isLt) :: s.drop (i + (d + 1).toNat) := by
-- proof
  cases d with
  | ofNat n => simp [List.permute]
  | negSucc n => simp [List.permute, Int.negSucc_eq] <;> omega


-- created on 2025-06-07
-- updated on 2026-12-05
