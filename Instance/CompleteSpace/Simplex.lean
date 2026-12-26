module
public import Instance.IsClosed.Simplex
@[expose] public section


section

variable {S : Type u} [Fintype S]

instance : CompleteSpace (Simplex S : Type _) :=
  IsClosed.completeSpace_coe (hs := inferInstance)

end
