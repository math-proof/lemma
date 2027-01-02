module
public import Structure.v1.Atlas.AlgebraNotes.code.DehnInvariant
@[expose] public section
open Real TensorProduct Module


open DehnInvariant

noncomputable def DehnInvariant.dehnInvariant (edges : List Edge) : DehnGroup :=
  (edges.map (fun e => e.length ⊗ₜ[ℤ] (↑e.angle : AddCircle (2 * π)))).sum
