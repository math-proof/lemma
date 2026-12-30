module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.NumberTheoryI.code.DirichletCharacters
open DirichletCharacter in Filter Topology CharacterGroup
open Filter Topology
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[prop_18_33_mulEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
@[path]
private lemma main
  [CommGroup G]
  [Fintype G] :
-- imply
  Nonempty (CharacterGroup G ≃* G) :=
-- proof
  CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ


/--
[prop_18_33_mulEquiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
public abbrev CharacterGroup.prop_18_33_mulEquiv := @_root_.main


/--
[cor_18_34](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
@[path]
private lemma cor_18_34_path
  [CommGroup G]
  [Fintype G]
  {g : G} :
-- imply
  g = 1 ↔ ∀ χ : CharacterGroup G, χ g = 1 := by
-- proof
  constructor
  · rintro rfl; intro χ; exact map_one χ
  · intro h
    exact (CommGroup.forall_apply_eq_apply_iff G (M := ℂ) (g := g) (g' := 1)).mp
      fun φ => by simp [h φ]


/--
[cor_18_34](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
public abbrev CharacterGroup.cor_18_34 := @_root_.cor_18_34_path


/--
[cor_18_34_part2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
@[path]
private lemma cor_18_34_part2_path
  [CommGroup G]
  [Fintype G]
  {χ : CharacterGroup G} :
-- imply
  χ = 1 ↔ ∀ g : G, χ g = 1 := by
-- proof
  constructor
  · intro h g
    simp [h]
  · intro h
    ext g
    simp [h g]


/--
[cor_18_34_part2](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
public abbrev CharacterGroup.cor_18_34_part2 := @_root_.cor_18_34_part2_path


/--
[characters_separate_points](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
@[path]
private lemma characters_separate_points_path
  [CommGroup G]
  [Fintype G] :
-- imply
  (∀ g : G, g = 1 ↔ ∀ χ : CharacterGroup G, χ g = 1) ∧ (∀ χ : CharacterGroup G, χ = 1 ↔ ∀ g : G, χ g = 1) :=
-- proof
  ⟨cor_18_34_path, cor_18_34_part2_path⟩


/--
[characters_separate_points](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
public abbrev CharacterGroup.characters_separate_points := @_root_.characters_separate_points_path


/--
[thm_18_13_existence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
@[path]
private lemma thm_18_13_existence_path
  [CommMonoidWithZero R]
  {n : ℕ}
  {χ : DirichletCharacter R n} :
-- imply
  χ.primitiveCharacter.IsPrimitive ∧ changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ :=
-- proof
  ⟨χ.primitiveCharacter_isPrimitive, χ.changeLevel_primitiveCharacter⟩


/--
[thm_18_13_existence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
public abbrev DirichletCharacter.thm_18_13_existence := @_root_.thm_18_13_existence_path


/--
[thm_18_13_unique_level](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
@[path]
private lemma thm_18_13_unique_level_path
  [CommMonoidWithZero R]
  {n : ℕ}
  {χ : DirichletCharacter R n}
  {m : ℕ}
  {χ' : DirichletCharacter R m}
-- given
  (hn : n ≠ 0)
  (hm : m ∣ n)
  (hind : changeLevel hm χ' = χ)
  (hprim : χ'.IsPrimitive) :
-- imply
  m = χ.conductor := by
-- proof
  have hm_cond : m ∈ χ.conductorSet := ⟨hm, χ', hind.symm⟩
  have hc_dvd_m : χ.conductor ∣ m := conductor_dvd_of_mem_conductorSet χ hn hm_cond
  have hm_ne : m ≠ 0 := fun h => hn (Nat.eq_zero_of_zero_dvd (h ▸ hm))
  haveI : NeZero n := ⟨hn⟩
  haveI : NeZero m := ⟨hm_ne⟩
  have key : χ' = changeLevel hc_dvd_m χ.primitiveCharacter := by
    apply changeLevel_injective hm
    rw [hind, ← changeLevel_trans χ.primitiveCharacter hc_dvd_m hm,
      changeLevel_primitiveCharacter]
  have hft : χ'.FactorsThrough χ.conductor := ⟨hc_dvd_m, χ.primitiveCharacter, key⟩
  have h_cond_le : χ'.conductor ≤ χ.conductor := Nat.sInf_le hft
  rw [(isPrimitive_def χ').mp hprim] at h_cond_le
  exact ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm_ne) hc_dvd_m).antisymm h_cond_le).symm


/--
[thm_18_13_unique_level](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
public abbrev DirichletCharacter.thm_18_13_unique_level := @_root_.thm_18_13_unique_level_path


/--
[thm_18_13_unique_char](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
@[path]
private lemma thm_18_13_unique_char_path
  [CommMonoidWithZero R]
  {n : ℕ}
  {χ : DirichletCharacter R n}
  {χ' : DirichletCharacter R χ.conductor}
-- given
  (hn : n ≠ 0)
  (hm : χ.conductor ∣ n)
  (hind : changeLevel hm χ' = χ)
  (hprim : χ'.IsPrimitive) :
-- imply
  χ' = χ.primitiveCharacter := by
-- proof
  haveI : NeZero n := ⟨hn⟩
  apply changeLevel_injective hm
  rw [hind, changeLevel_primitiveCharacter]


/--
[thm_18_13_unique_char](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
public abbrev DirichletCharacter.thm_18_13_unique_char := @_root_.thm_18_13_unique_char_path


/--
[thm_18_13](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/DirichletCharacters.lean)
-/
@[path]
private lemma thm_18_13_path
  [CommMonoidWithZero R]
  {n : ℕ}
  {χ : DirichletCharacter R n}
-- given
  (hn : n ≠ 0) :
-- imply
  (χ.primitiveCharacter.IsPrimitive ∧ changeLevel χ.conductor_dvd_level χ.primitiveCharacter = χ) ∧ (∀ {m : ℕ} (hm : m ∣ n) (χ' : DirichletCharacter R m), changeLevel hm χ' = χ → χ'.IsPrimitive → ∃ (heq : m = χ.conductor), heq ▸ χ' = χ.primitiveCharacter) := by
-- proof
  refine ⟨thm_18_13_existence_path χ, ?_⟩
  intro m hm χ' hind hprim
  have heq : m = χ.conductor := thm_18_13_unique_level_path χ hn hm χ' hind hprim
  exact ⟨heq, by subst heq; exact thm_18_13_unique_char_path χ hn hm χ' hind hprim⟩
open Filter Topology


-- created on 2026-10-23
-- updated on 2026-12-30