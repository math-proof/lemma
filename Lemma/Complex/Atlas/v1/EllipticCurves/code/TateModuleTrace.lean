module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.EllipticCurves.code.TateModuleTrace
public import Syntax.Term.Pow_List
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open WeierstrassCurve.Affine


/--
[Isogeny.restrictTorsion_coe](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/TateModuleTrace.lean)
-/
@[path]
private lemma main
  {F : Type u} [Field F] [DecidableEq F]
  {E : WeierstrassCurve.Affine F}
  {α : Isogeny E E}
  {n : ℤ}
  {P : torsionSubgroup E n} :
-- imply
  (α.restrictTorsion n P).val = α.toAddMonoidHom P.val :=
-- proof
  rfl

/--
[Matrix.cayleyHamilton_fin_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/TateModuleTrace.lean)
-/
@[path]
private lemma cayleyHamilton_fin_two_path
  {n : ℕ}
  {M : ZMod n ^ [2, 2]} :
-- imply
  M * M - M.trace • M + M.det • (1 : ZMod n ^ [2, 2]) = 0 := by
-- proof
  have htr : M.trace = M 0 0 + M 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    simp [Matrix.det_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, htr, hdet] <;>
    ring

/--
[Matrix.constraint_from_two_char_polys](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/TateModuleTrace.lean)
-/
@[path]
private lemma constraint_from_two_char_polys_path
  {n : ℕ}
  {M : ZMod n ^ [2, 2]}
  {t d : ZMod n}
-- given
  (h : M * M - t • M + d • (1 : ZMod n ^ [2, 2]) = 0)
  (h' : M * M - M.trace • M + M.det • (1 : ZMod n ^ [2, 2]) = 0) :
-- imply
  (M.trace - t) • M + (d - M.det) • (1 : ZMod n ^ [2, 2]) = 0 := by
-- proof
  have key : M * M - M.trace • M + M.det • 1 - (M * M - t • M + d • 1) =
    (t - M.trace) • M + (M.det - d) • (1 : ZMod n ^ [2, 2]) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
    ring
  have h_eq : (t - M.trace) • M + (M.det - d) • (1 : ZMod n ^ [2, 2]) = 0 := by
    rw [← key, h', h, sub_zero]
  have hneg : (M.trace - t) • M + (d - M.det) • (1 : ZMod n ^ [2, 2]) =
    -((t - M.trace) • M + (M.det - d) • (1 : ZMod n ^ [2, 2])) := by
    ext i j
    simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, smul_eq_mul]
    ring
  rw [hneg, h_eq, neg_zero]

/--
[Isogeny.restrictTorsion_coe](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/TateModuleTrace.lean)
-/
public abbrev Isogeny.restrictTorsion_coe
  {F : Type u} [Field F] [DecidableEq F]
  {E : WeierstrassCurve.Affine F}
  {α : Isogeny E E}
  {n : ℤ}
  {P : torsionSubgroup E n} :
-- imply
  (α.restrictTorsion n P).val = α.toAddMonoidHom P.val :=
-- proof
  main

/--
[Matrix.cayleyHamilton_fin_two](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/TateModuleTrace.lean)
-/
public abbrev Matrix.cayleyHamilton_fin_two
  {n : ℕ}
  {M : ZMod n ^ [2, 2]} :
-- imply
  M * M - M.trace • M + M.det • (1 : ZMod n ^ [2, 2]) = 0 :=
-- proof
  cayleyHamilton_fin_two_path

/--
[Matrix.constraint_from_two_char_polys](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/EllipticCurves/code/TateModuleTrace.lean)
-/
public abbrev Matrix.constraint_from_two_char_polys
  {n : ℕ}
  {M : ZMod n ^ [2, 2]}
  {t d : ZMod n}
-- given
  (h : M * M - t • M + d • (1 : ZMod n ^ [2, 2]) = 0)
  (h' : M * M - M.trace • M + M.det • (1 : ZMod n ^ [2, 2]) = 0) :
-- imply
  (M.trace - t) • M + (d - M.det) • (1 : ZMod n ^ [2, 2]) = 0 :=
-- proof
  constraint_from_two_char_polys_path h h'


-- created on 2026-10-23
-- updated on 2026-12-28
