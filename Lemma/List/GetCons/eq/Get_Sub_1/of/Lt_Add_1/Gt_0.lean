module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public section


@[path]
private lemma main
  {tail : List α}
-- given
  (h₀ : i < tail.length + 1)
  (h₁ : i > 0)
  (head : α) :
-- imply
  (head :: tail)[i] = tail[i - 1]'((Nat.sub_lt_iff_lt_add (Nat.succ_le_of_lt h₁)).mpr h₀) :=
-- proof
  Nat.rec
    (motive := fun n => ∀ (hn : n < tail.length + 1) (hgt : n > 0),
      (head :: tail)[n]'hn =
        tail[n - 1]'((Nat.sub_lt_iff_lt_add (Nat.succ_le_of_lt hgt)).mpr hn))
    (fun _ h₁ => absurd h₁ (Nat.not_lt_zero 0))
    (fun k _ h₀ _ =>
      List.getElem_cons_succ (a := head) (as := tail) k
        (Nat.succ_lt_succ (Nat.lt_of_succ_lt_succ h₀)))
    i h₀ h₁


-- created on 2025-05-15
-- updated on 2026-11-30
