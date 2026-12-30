module
public import Theorem.Analysis.Section_3_4.Part4
@[expose] public section


/-- The power set via characteristic functions, [Exercise 3.4.6](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_4.lean). -/
def Chapter3.SetTheory.Set.powerset [SetTheory] (X : Chapter3.Set) : Chapter3.Set :=
  (({0, 1} ^ X) : Chapter3.Set).replace
    (P := fun a y => ∃ f : X → ({0, 1} : Chapter3.Set),
      (f : Object) = a.val ∧ y = (X.specify (fun x => (f x).val = 1) : Object))
    (by
      rintro a y z ⟨⟨f, hf, rfl⟩, ⟨g, hg, rfl⟩⟩
      obtain rfl := (SetTheory.Set.coe_of_fun_inj f g).mp (hf.trans hg.symm)
      rfl)
