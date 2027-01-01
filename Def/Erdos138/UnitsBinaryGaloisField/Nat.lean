module
public import Abbrev.Erdos138.Type.Nat
@[expose] public section


noncomputable def Erdos138.primitiveBinaryUnit (p : ℕ) : (BinaryGaloisField p)ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (BinaryGaloisField p)ˣ))

