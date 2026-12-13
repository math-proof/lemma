module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.LieGroups.code.LieSimplicityBridge


public abbrev LieSubmodule.mem_ofUEASubmodule
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  [AddCommGroup M]
  [Module R M]
  [LieRingModule L M]
  [LieModule R L M]
  [Module (UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]
  {N : Submodule (UniversalEnvelopingAlgebra R L) M}
  {m : M}
-- given
  (hcompat : ∀ (x : L) (m : M), ⁅x, m⁆ = UniversalEnvelopingAlgebra.ι R (L := L) x • m) :
-- imply
  m ∈ LieSubmodule.ofUEASubmodule hcompat N ↔ m ∈ N :=
-- proof
  Iff.rfl

public abbrev isSimpleOrder_submodule_of_isIrreducible
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  [AddCommGroup M]
  [Module R M]
  [LieRingModule L M]
  [LieModule R L M]
  [Module (UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]
  [hirr : LieModule.IsIrreducible R L M]
-- given
  (hcompat : ∀ (x : L) (m : M), ⁅x, m⁆ = UniversalEnvelopingAlgebra.ι R (L := L) x • m) :
-- imply
  IsSimpleOrder (Submodule (UniversalEnvelopingAlgebra R L) M) := by
-- proof
  have hnt : Nontrivial M :=
    (LieSubmodule.nontrivial_iff R L M).mp hirr.toNontrivial
  have hsub : Nontrivial (Submodule (UniversalEnvelopingAlgebra R L) M) :=
    (Submodule.nontrivial_iff (UniversalEnvelopingAlgebra R L)).mpr hnt
  refine @IsSimpleOrder.of_forall_eq_top (Submodule (UniversalEnvelopingAlgebra R L) M) _ _ hsub ?_
  intro N hN
  have h := hirr.eq_bot_or_eq_top (LieSubmodule.ofUEASubmodule hcompat N)
  obtain hbot | htop := h
  ·
    exfalso
    apply hN
    ext m
    simp only [Submodule.mem_bot]
    constructor
    ·
      intro hm
      have hmem : m ∈ LieSubmodule.ofUEASubmodule hcompat N :=
        (LieSubmodule.mem_ofUEASubmodule (N := N) (m := m) hcompat).mpr hm
      rw [hbot] at hmem
      exact (LieSubmodule.mem_bot m).mp hmem
    ·
      intro hm
      simpa only [hm] using N.zero_mem
  ·
    ext m
    simp only [Submodule.mem_top, iff_true]
    apply (LieSubmodule.mem_ofUEASubmodule (N := N) (m := m) hcompat).mp
    rw [htop]
    exact LieSubmodule.mem_top m

public abbrev LieModule.isSimpleModule_of_isIrreducible
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  [AddCommGroup M]
  [Module R M]
  [LieRingModule L M]
  [LieModule R L M]
  [Module (UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]
  [hirr : LieModule.IsIrreducible R L M]
-- given
  (hcompat : ∀ (x : L) (m : M), ⁅x, m⁆ = UniversalEnvelopingAlgebra.ι R (L := L) x • m) :
-- imply
  IsSimpleModule (UniversalEnvelopingAlgebra R L) M :=
-- proof
  IsSimpleModule.mk (toIsSimpleOrder := isSimpleOrder_submodule_of_isIrreducible hcompat)


/--
[LieSubmodule.mem_ofUEASubmodule](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/LieSimplicityBridge.lean)
-/
@[path]
private lemma main
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  [AddCommGroup M]
  [Module R M]
  [LieRingModule L M]
  [LieModule R L M]
  [Module (UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]
  {N : Submodule (UniversalEnvelopingAlgebra R L) M}
  {m : M}
-- given
  (hcompat : ∀ (x : L) (m : M), ⁅x, m⁆ = UniversalEnvelopingAlgebra.ι R (L := L) x • m) :
-- imply
  m ∈ LieSubmodule.ofUEASubmodule hcompat N ↔ m ∈ N :=
-- proof
  LieSubmodule.mem_ofUEASubmodule (N := N) (m := m) hcompat

/--
[isSimpleOrder_submodule_of_isIrreducible](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/LieSimplicityBridge.lean)
-/
@[path]
private lemma simpleOrder
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  [AddCommGroup M]
  [Module R M]
  [LieRingModule L M]
  [LieModule R L M]
  [Module (UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]
  [LieModule.IsIrreducible R L M]
-- given
  (hcompat : ∀ (x : L) (m : M), ⁅x, m⁆ = UniversalEnvelopingAlgebra.ι R (L := L) x • m) :
-- imply
  IsSimpleOrder (Submodule (UniversalEnvelopingAlgebra R L) M) :=
-- proof
  isSimpleOrder_submodule_of_isIrreducible hcompat

/--
[LieModule.isSimpleModule_of_isIrreducible](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/LieSimplicityBridge.lean)
-/
@[path]
private lemma isSimpleModule_of_isIrreducible
  [CommRing R]
  [LieRing L]
  [LieAlgebra R L]
  [AddCommGroup M]
  [Module R M]
  [LieRingModule L M]
  [LieModule R L M]
  [Module (UniversalEnvelopingAlgebra R L) M]
  [IsScalarTower R (UniversalEnvelopingAlgebra R L) M]
  [LieModule.IsIrreducible R L M]
-- given
  (hcompat : ∀ (x : L) (m : M), ⁅x, m⁆ = UniversalEnvelopingAlgebra.ι R (L := L) x • m) :
-- imply
  IsSimpleModule (UniversalEnvelopingAlgebra R L) M :=
-- proof
  LieModule.isSimpleModule_of_isIrreducible hcompat


-- created on 2026-10-23
-- updated on 2026-12-13
