import Initialize.Tactic.Attr.Basic


/--
attribute generated:
- [path](?lemma=Bool.AndBFn.is.AndBFnIte)
- [comm](?lemma=Bool.AndBFn.is.AndBFnIte)
- [mp and](?lemma=Bool.AndBFn.is.AndBFnIte)
- [mpr and](?lemma=Bool.AndBFn.is.AndBFnIte)
- [mp.comm and](?lemma=Bool.AndBFn.is.AndBFnIte)
- [mpr.comm and](?lemma=Bool.AndBFn.is.AndBFnIte)
- [comm.is](?lemma=Bool.AndBFn.is.AndBFnIte)
-/
@[path, comm, mp and, mpr and, mp.comm and, mpr.comm and, comm.is]
private lemma main
  [Decidable p]
-- given
  (R : α → β → Prop)
  (a b : α) :
-- imply
  R a c ∧ p ↔ R (if p then
    a
  else
    b) c ∧ p := by
-- proof
  aesop


-- created on 2025-07-29
