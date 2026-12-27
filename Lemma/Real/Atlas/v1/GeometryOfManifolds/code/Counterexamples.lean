module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.AdvancedKahler
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Def.v1.Atlas.GeometryOfManifolds.code.Counterexamples.Part5
public import Structure.KodairaThurstonManifold.FunctionNat.Type.DifferentialFormSpace_VF.IsCompactSymplectic_VFInst.HasLieBracket_VFInst.SymplecticManifold_VFInst.AlmostComplexStr_VFInst.HasHodgeNumbers_VFInst.EqBettiHodge13
public import Structure.CP2TripleSumData.FunctionNat.Type.DifferentialFormSpace_VF.AlmostComplexStr_VFInst.NotNonemptySymplecticManifold_VFInst.All_NotIsIntegrable_VFInst
open DifferentialFormSpace KTGamma


public abbrev freeAbelianRank_Z3 :
-- imply
  FreeAbelianRank.rank (G := Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) = 3 := by
-- proof
  rfl

public abbrev KTGamma.abelianizationFreeRank_eq_three :
-- imply
  KTGamma.abelianizationFreeRank = 3 := by
-- proof
  unfold KTGamma.abelianizationFreeRank
  exact freeAbelianRank_Z3

public abbrev kodaira_thurston_first_betti
  {M : KodairaThurstonManifold} :
-- imply
  M.hodge.betti 1 = 3 :=
-- proof
  M.betti_one_eq_three

public abbrev kodaira_thurston_not_kahler
  {Ω : ℕ → Type*}
  [inst : DifferentialFormSpace Ω VF]
  [hcs : IsCompactSymplectic Ω VF]
  [hbr : HasLieBracket Ω VF]
  {S : SymplecticManifold Ω VF}
  [hH : @HasHodgeNumbers Ω VF inst]
-- given
  (J : AlmostComplexStr (inst := inst))
  (hb1 : hH.betti 1 = 3) :
-- imply
  ¬ IsKahler S J := by
-- proof
  intro hK
  have ⟨m, hm⟩ := compact_kahler_odd_betti_even (S := S) (k := 1) J hK (by norm_num)
  omega

public abbrev ext_eq
  {g h : KTGamma}
-- given
  (ha : g.a = h.a)
  (hb : g.b = h.b)
  (hc : g.c = h.c)
  (hd : g.d = h.d) :
-- imply
  g = h := by
-- proof
  apply KTGamma.ext ha hb hc hd

public abbrev mul_def_eq
-- given
  (g h : KTGamma) :
-- imply
  g * h = mul' g h := by
-- proof
  apply KTGamma.mul_def g h

public abbrev one_def_eq :
-- imply
  (1 : KTGamma) = one' := by
-- proof
  apply KTGamma.one_def

public abbrev inv_def_eq
  {g : KTGamma} :
-- imply
  g⁻¹ = inv' g := by
-- proof
  apply g.inv_def

public abbrev generator3_eq_commutator_eq :
-- imply
  generator3 = mk 0 1 0 0 * mk 0 0 0 1 * (mk 0 1 0 0)⁻¹ * (mk 0 0 0 1)⁻¹ := by
-- proof
  apply KTGamma.generator3_eq_commutator

public abbrev of_generator3_eq_one_eq :
-- imply
  Abelianization.of generator3 = 1 := by
-- proof
  apply KTGamma.of_generator3_eq_one

public abbrev of_c_component_trivial_eq
  {c : ℤ} :
-- imply
  Abelianization.of (mk 0 0 c 0) = (1 : Abelianization KTGamma) := by
-- proof
  apply KTGamma.of_c_component_trivial c

public abbrev of_eq_of_drop_c_eq
  {a b c d : ℤ} :
-- imply
  Abelianization.of (mk a b c d) = Abelianization.of (mk a b 0 d) := by
-- proof
  apply KTGamma.of_eq_of_drop_c a b c d

public abbrev liftedProj_sectionHom_eq :
-- imply
  liftedProj.comp sectionHom = MonoidHom.id _ := by
-- proof
  apply KTGamma.liftedProj_sectionHom

public abbrev sectionHom_liftedProj_eq :
-- imply
  sectionHom.comp liftedProj = MonoidHom.id _ := by
-- proof
  apply KTGamma.sectionHom_liftedProj


/--
[freeAbelianRank_Z3](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma main :
-- imply
  FreeAbelianRank.rank (G := Multiplicative ℤ × Multiplicative ℤ × Multiplicative ℤ) = 3 :=
-- proof
  freeAbelianRank_Z3

/--
[KTGamma.abelianizationFreeRank_eq_three](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma abelianizationFreeRank_eq_three_path :
-- imply
  KTGamma.abelianizationFreeRank = 3 :=
-- proof
  KTGamma.abelianizationFreeRank_eq_three

/--
[kodaira_thurston_first_betti](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma kodaira_thurston_first_betti_path
  {M : KodairaThurstonManifold} :
-- imply
  M.hodge.betti 1 = 3 :=
-- proof
  kodaira_thurston_first_betti (M := M)

/--
[kodaira_thurston_not_kahler](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma kodaira_thurston_not_kahler_path
  {Ω : ℕ → Type*} [inst : DifferentialFormSpace Ω VF] [IsCompactSymplectic Ω VF] [HasLieBracket Ω VF]
  {S : SymplecticManifold Ω VF} [hH : @HasHodgeNumbers Ω VF inst]
-- given
  (J : AlmostComplexStr (inst := inst))
  (h_b1 : hH.betti 1 = 3) :
-- imply
  ¬ IsKahler S J :=
-- proof
  kodaira_thurston_not_kahler (Ω := Ω) (S := S) J h_b1

/--
[ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma ext_eq_path
  {g h : KTGamma}
-- given
  (h_a : g.a = h.a)
  (h_b : g.b = h.b)
  (h_c : g.c = h.c)
  (h_d : g.d = h.d) :
-- imply
  g = h :=
-- proof
  ext_eq h_a h_b h_c h_d

/--
[mul_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma mul_def_eq_path
-- given
  (g h : KTGamma) :
-- imply
  g * h = mul' g h :=
-- proof
  mul_def_eq g h

/--
[one_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma one_def_eq_path :
-- imply
  (1 : KTGamma) = one' :=
-- proof
  one_def_eq

/--
[inv_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma inv_def_eq_path
  {g : KTGamma} :
-- imply
  g⁻¹ = inv' g :=
-- proof
  inv_def_eq (g := g)

/--
[generator3_eq_commutator](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma generator3_eq_commutator_eq_path :
-- imply
  generator3 = mk 0 1 0 0 * mk 0 0 0 1 * (mk 0 1 0 0)⁻¹ * (mk 0 0 0 1)⁻¹ :=
-- proof
  generator3_eq_commutator_eq

/--
[of_generator3_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma of_generator3_eq_one_eq_path :
-- imply
  Abelianization.of generator3 = 1 :=
-- proof
  of_generator3_eq_one_eq

/--
[of_c_component_trivial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma of_c_component_trivial_eq_path
  {c : ℤ} :
-- imply
  Abelianization.of (mk 0 0 c 0) = (1 : Abelianization KTGamma) :=
-- proof
  of_c_component_trivial_eq (c := c)

/--
[of_eq_of_drop_c](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma of_eq_of_drop_c_eq_path
  {a b c d : ℤ} :
-- imply
  Abelianization.of (mk a b c d) = Abelianization.of (mk a b 0 d) :=
-- proof
  of_eq_of_drop_c_eq (a := a) (b := b) (c := c) (d := d)

/--
[liftedProj_sectionHom](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma liftedProj_sectionHom_eq_path :
-- imply
  liftedProj.comp sectionHom = MonoidHom.id _ :=
-- proof
  liftedProj_sectionHom_eq

/--
[sectionHom_liftedProj](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean)
-/
@[path]
private lemma sectionHom_liftedProj_eq_path :
-- imply
  sectionHom.comp liftedProj = MonoidHom.id _ :=
-- proof
  sectionHom_liftedProj_eq


-- created on 2026-10-23
-- updated on 2026-12-14
