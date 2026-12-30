module
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=List.Eq_Replicate.is.EqLength.All_Eq)
- [mp](?lemma=List.EqLength.Eq_Replicate.All_Eq)
- [mpr](?lemma=List.Eq_Replicate.EqLength.All_Eq)
-/
@[path, mp, mpr]
private lemma main
-- given
  (l : List α)
  (n : ℕ)
  (a : α) :
-- imply
  l = List.replicate n a ↔ l.length = n ∧ ∀ b ∈ l, b = a :=
-- proof
  List.eq_replicate_iff

-- Preserve the names exported before `@[mp]` / `@[mpr]` dropped `.of.`.
public section
alias List.EqLength.All_Eq.of.Eq_Replicate := List.EqLength.Eq_Replicate.All_Eq
alias List.Eq_Replicate.of.EqLength.All_Eq := List.Eq_Replicate.EqLength.All_Eq
end


-- created on 2025-08-02
-- updated on 2026-12-30
