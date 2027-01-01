module
public import Theorem.FC.OpenQuantumProblem35_ame_9_10_open_solution.Part6
@[expose] public section


namespace OpenQuantumProblem35

def permRestEquiv (π : Equiv.Perm (Fin 9)) :
    {i : Fin 9 // i ∉ permFirstSet π} ≃ Fin 5 where
  toFun i := ⟨(π i.1).1 - 4, by
    have hn : ¬ (π i.1).1 < 4 := by simpa [permFirstSet] using i.2
    have hu : (π i.1).1 < 9 := (π i.1).2
    omega⟩
  invFun k := ⟨π.symm ⟨k.1 + 4, by omega⟩, by
    simp only [permFirstSet_mem, Equiv.apply_symm_apply]
    omega⟩
  left_inv i := by
    apply Subtype.ext
    apply π.injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    have hn : ¬ (π i.1).1 < 4 := by simpa [permFirstSet] using i.2
    omega
  right_inv k := by
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    omega

end OpenQuantumProblem35
