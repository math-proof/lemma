module
public import Def.v1.Atlas.Buildings.code.CoxeterGroup.SignedPermGroup
@[expose] public section


namespace SignedPerm

/-- The signed permutation group (hyperoctahedral group) $S_n^\pm = (\{\pm 1\})^n \rtimes S_n$,
the Coxeter group of type $C_n$ (Section 10.2). -/
abbrev SignedPermGroup (n : ℕ) := SignGroup n ⋊[signGroupPermAction n] Equiv.Perm (Fin n)

end SignedPerm
