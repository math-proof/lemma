module
public import Structure.IsContragredientLieModule.Function_Function.All_ImpAll_EqPairing.All_ImpAll_EqPairing.All_EqAddPairingS
@[expose] public section


def IsContragredientLieModule.symm {R : Type*} [CommRing R]
    {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra R 𝔤]
    {V : Type*} [AddCommGroup V] [Module R V] [LieRingModule 𝔤 V] [LieModule R 𝔤 V]
    {W : Type*} [AddCommGroup W] [Module R W] [LieRingModule 𝔤 W] [LieModule R 𝔤 W]
    (h : IsContragredientLieModule (R := R) (𝔤 := 𝔤) V W) :
    IsContragredientLieModule (R := R) (𝔤 := 𝔤) W V where
  pairing :=
    { toFun := fun w =>
        { toFun := fun v => h.pairing v w
          map_add' := fun v₁ v₂ => by simp [map_add]
          map_smul' := fun r v => by simp [map_smul] }
      map_add' := fun w₁ w₂ => by
        ext v; simp [map_add]
      map_smul' := fun r w => by
        ext v; simp [map_smul] }
  nondegenerate_left := fun w hw => h.nondegenerate_right w (fun v => hw v)
  nondegenerate_right := fun v hv => h.nondegenerate_left v (fun w => hv w)
  equivariant := fun x w v => by
    have h_eq := h.equivariant x v w


    rw [add_comm]
    exact h_eq
