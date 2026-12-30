module
public import Theorem.Analysis.Section_3_4.Part4
@[expose] public section


/-- Identify function objects with functions for [Exercise 3.6.4](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_6.lean). -/
noncomputable def Chapter3.SetTheory.Set.pow_fun_equiv [Chapter3.SetTheory]
    {A B : Chapter3.Set} : ↑(A ^ B) ≃ (B → A) :=
  (Equiv.ofBijective
    (fun f : B → A => (⟨f, (powerset_axiom _).mpr ⟨f, rfl⟩⟩ : ↑(A ^ B)))
    (by
      constructor
      · intro f g h
        exact (coe_of_fun_inj f g).mp (congrArg Subtype.val h)
      · intro x
        obtain ⟨f, hf⟩ := (powerset_axiom _).mp x.property
        exact ⟨f, Subtype.ext hf⟩)).symm
