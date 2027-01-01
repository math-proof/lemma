module
public import Theorem.FC.OpenQuantumProblem35_ame_9_10_open_solution.Part6
@[expose] public section


namespace OpenQuantumProblem35

def permFrontEquiv (π : Equiv.Perm (Fin 9)) : permFirstSet π ≃ Fin 4 where
  toFun i := ⟨(π i.1).1, (permFirstSet_mem π i.1).mp i.2⟩
  invFun k := ⟨π.symm ⟨k.1, by omega⟩, by simp⟩
  left_inv i := by ext; simp
  right_inv k := by ext; simp

end OpenQuantumProblem35
