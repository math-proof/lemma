module
public import Theorem.Data.Set.Sets
public import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Set.In_Ioc.is.Lt.et.Le)
- [comm](?lemma=Set.Lt.et.Le.is.In_Ioc)
- [mp](?lemma=Set.Lt.et.Le.of.In_Ioc)
- [mpr](?lemma=Set.In_Ioc.of.Lt.et.Le)
-/
@[path, comm, mp, mpr]
private lemma main
  [Preorder α]
-- given
  (a b : α) :
-- imply
  x ∈ Ioc a b ↔ a < x ∧ x ≤ b := by
-- proof
  rfl



-- Compatibility for callers using the original names.
public section
alias Set.In_Ioc.is.Lt.Le := Set.In_Ioc.is.Lt.et.Le
alias Set.Lt.Le.is.In_Ioc := Set.Lt.et.Le.is.In_Ioc
alias Set.Lt.Le.of.In_Ioc := Set.Lt.et.Le.of.In_Ioc
alias Set.In_Ioc.of.Lt.Le := Set.In_Ioc.of.Lt.et.Le
end

-- created on 2025-03-02
-- updated on 2026-12-30
