module
public import Theorem.Analysis.Section_3_5.Part6
@[expose] public section


namespace Chapter3

/-- Connections with Mathlib's {name}`Set.pi` -/
noncomputable abbrev SetTheory.Set.iProd_equiv_pi [SetTheory] (I:Set) (X: I → Set) :
    iProd X ≃ Set.pi .univ (fun i:I ↦ ((X i):_root_.Set Object)) := {
  toFun t := ⟨fun i ↦ ((mem_iProd (X := X) _).mp t.property).choose i, by simp⟩
  invFun x :=
    ⟨tuple (X := X) fun i ↦ ⟨x.val i, by have := x.property i; simpa⟩, by apply tuple_mem_iProd⟩
  left_inv t := by ext; rw [((mem_iProd (X := X) _).mp t.property).choose_spec, tuple_inj]
  right_inv x := by
    ext; dsimp
    generalize_proofs _ h
    rw [←(tuple_inj _ _).mp h.choose_spec]
}

end Chapter3
