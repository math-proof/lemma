module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isIntegral_iff_mem_lifts](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Minpoly/IntegrallyClosed.lean)
-/
@[path]
private lemma main
  [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  {x : L}
-- given
  (hx : IsAlgebraic K x) :
-- imply
  IsIntegral R x ↔ minpoly K x ∈ Polynomial.lifts (algebraMap R K) := by
-- proof
  constructor
  · intro h
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' K h]
    exact Polynomial.mem_lifts _ |>.mpr ⟨_, rfl⟩
  · intro h
    obtain ⟨q, hq, -, hqmonic⟩ :=
      Polynomial.lifts_and_natDegree_eq_and_monic h (minpoly.monic hx.isIntegral)
    refine ⟨q, hqmonic, ?_⟩
    have hroot : Polynomial.aeval x (minpoly K x) = 0 := minpoly.aeval K x
    rw [← hq] at hroot
    rwa [Polynomial.aeval_map_algebraMap] at hroot


/--
[isIntegral_iff_mem_lifts](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Minpoly/IntegrallyClosed.lean)
-/
public abbrev minpoly.isIntegral_iff_mem_lifts := @_root_.main



/--
[isIntegral_iff_coeff_mem_range](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/FieldTheory/Minpoly/IntegrallyClosed.lean)
-/
@[path]
private lemma isIntegral_iff_coeff_mem_range_path
  [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
  {x : L}
-- given
  (hx : IsAlgebraic K x) :
-- imply
  IsIntegral R x ↔ ∀ n, (minpoly K x).coeff n ∈ Set.range (algebraMap R K) := by
-- proof
  rw [main hx, Polynomial.lifts_iff_coeff_lifts]


-- created on 2026-10-20
-- updated on 2026-12-30