module
public import Theorem.Analysis.Section_3_5
@[expose] public section
open Chapter3 Chapter3.SetTheory.Set


/-- Kuratowski encoding of ordered pairs, [Exercise 3.5.1](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_5.lean). -/
def Chapter3.OrderedPair.toObject [SetTheory] : OrderedPair ↪ Object := {
  toFun p := ({ (({p.fst} : Chapter3.Set) : Object), (({p.fst, p.snd} : Chapter3.Set) : Object) } : Chapter3.Set)
  inj' := by
    have pair {a b c d : Object} (h : ({a,b}:Chapter3.Set) = {c,d}) :
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
      have e (x : Object) : x = a ∨ x = b ↔ x = c ∨ x = d := by
        rw [← mem_pair, ← mem_pair, h]
      have := e a; have := e b; have := e c; have := e d
      grind
    have single {a b c : Object} (h : ({a,b}:Chapter3.Set) = {c}) : a = c ∧ b = c := by
      have e (x : Object) : x = a ∨ x = b ↔ x = c := by
        rw [← mem_pair, h, mem_singleton]
      have := e a; have := e b
      grind
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    rw [OrderedPair.eq]
    rcases pair (coe_eq h) with ⟨u,v⟩ | ⟨u,v⟩
    · have e := coe_eq u
      have ac : a = c := by rw [← mem_singleton, ← e, mem_singleton]
      have bd := pair (coe_eq v)
      grind
    · have h1 := single (coe_eq u.symm)
      have h2 := single (coe_eq v)
      grind
}
