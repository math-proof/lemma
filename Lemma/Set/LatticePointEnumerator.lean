module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Geometry.LatticePointEnumerator
open scoped Pointwise
open LatticePointEnumerator
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[mem_stdLattice_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
@[path]
private lemma main
  {d : ℕ}
  {x : Fin d → ℝ} :
-- imply
  x ∈ stdLattice d ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = x i := by
-- proof
  unfold stdLattice
  rw [(Pi.basisFun ℝ (Fin d)).mem_span_iff_repr_mem ℤ x]
  simp [Pi.basisFun_repr]


/--
[mem_stdLattice_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
public abbrev LatticePointEnumerator.mem_stdLattice_iff := @_root_.main


/--
[zero_mem_stdLattice](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
@[path]
private lemma zero_mem_stdLattice_path
  {d : ℕ} :
-- imply
  (0 : Fin d → ℝ) ∈ stdLattice d :=
-- proof
  Submodule.zero_mem _


/--
[zero_mem_stdLattice](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
public abbrev LatticePointEnumerator.zero_mem_stdLattice := @_root_.zero_mem_stdLattice_path


/--
[latticeEnumerator_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
@[path]
private lemma latticeEnumerator_empty_path
  {d : ℕ}
  {t : ℝ} :
-- imply
  latticeEnumerator d ∅ t = 0 := by
-- proof
  simp [latticeEnumerator, latticePointSet]


/--
[latticeEnumerator_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
public abbrev LatticePointEnumerator.latticeEnumerator_empty := @_root_.latticeEnumerator_empty_path


/--
[translatedLatticeEnumerator_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
@[path]
private lemma translatedLatticeEnumerator_empty_path
  {d : ℕ}
  {t : ℝ}
  {x : Fin d → ℝ} :
-- imply
  translatedLatticeEnumerator d ∅ t x = 0 := by
-- proof
  simp [translatedLatticeEnumerator, translatedLatticePointSet]


/--
[translatedLatticeEnumerator_empty](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
public abbrev LatticePointEnumerator.translatedLatticeEnumerator_empty := @_root_.translatedLatticeEnumerator_empty_path


/--
[finite_latticePointSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
@[path]
private lemma finite_latticePointSet_path
  {d : ℕ}
  {P : Set (Fin d → ℝ)}
  {t : ℝ}
-- given
  (hb : Bornology.IsBounded P) :
-- imply
  Set.Finite (latticePointSet d P t) := by
-- proof
  unfold latticePointSet stdLattice
  exact ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin d)) (hb.smul₀ t)


/--
[finite_latticePointSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
public abbrev LatticePointEnumerator.finite_latticePointSet := @_root_.finite_latticePointSet_path


/--
[finite_latticePointSetPos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
@[path]
private lemma finite_latticePointSetPos_path
  {d : ℕ}
  {P : Set (Fin d → ℝ)}
  {t : {t : ℝ // 0 < t}}
-- given
  (hb : Bornology.IsBounded P) :
-- imply
  Set.Finite (latticePointSetPos d P t) :=
-- proof
  finite_latticePointSet_path d P t.val hb


/--
[finite_latticePointSetPos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
public abbrev LatticePointEnumerator.finite_latticePointSetPos := @_root_.finite_latticePointSetPos_path


/--
[finite_translatedLatticePointSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
@[path]
private lemma finite_translatedLatticePointSet_path
  {d : ℕ}
  {P : Set (Fin d → ℝ)}
  {t : ℝ}
  {x : Fin d → ℝ}
-- given
  (hb : Bornology.IsBounded P) :
-- imply
  Set.Finite (translatedLatticePointSet d P t x) := by
-- proof
  unfold translatedLatticePointSet stdLattice
  exact ZSpan.setFinite_inter _ ((hb.smul₀ t).add (Set.finite_singleton x).isBounded)


/--
[finite_translatedLatticePointSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
public abbrev LatticePointEnumerator.finite_translatedLatticePointSet := @_root_.finite_translatedLatticePointSet_path


/--
[finite_translatedLatticePointSetPos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Geometry/LatticePointEnumerator.lean)
-/
@[path]
private lemma finite_translatedLatticePointSetPos_path
  {d : ℕ}
  {P : Set (Fin d → ℝ)}
  {t : {t : ℝ // 0 < t}}
  {x : Fin d → ℝ}
-- given
  (hb : Bornology.IsBounded P) :
-- imply
  Set.Finite (translatedLatticePointSetPos d P t x) :=
-- proof
  finite_translatedLatticePointSet_path d P t.val x hb


-- created on 2026-10-20
-- updated on 2026-12-30