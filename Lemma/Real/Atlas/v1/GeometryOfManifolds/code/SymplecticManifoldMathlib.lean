module
public import Initialize.Tactic.Attr.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifoldMathlib
open SymplecticGeometry
open scoped TensorProduct


/--
[SymplecticManifold.map_perm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifoldMathlib.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {n : ℕ}
  {S : SymplecticManifold n E}
  {x : E}
  {v : Fin 2 → E}
  {σ : Equiv.Perm (Fin 2)} :
-- imply
  (S.ω x) (v ∘ σ) = Equiv.Perm.sign σ • (S.ω x) v :=
-- proof
  (S.ω x).map_perm v σ

/--
[SymplecticManifold.isClosed](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifoldMathlib.lean)
-/
@[path]
private lemma isClosed
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {n : ℕ}
  {S : SymplecticManifold n E}
  {x : E} :
-- imply
  extDeriv S.ω x = 0 :=
-- proof
  S.closed x

/--
[SymplecticManifold.isNondegenerate](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifoldMathlib.lean)
-/
@[path]
private lemma isNondegenerate
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  {n : ℕ}
  {S : SymplecticManifold n E}
  {x : E} :
-- imply
  AlternatingMap.wedgePower ((S.ω x).toAlternatingMap) n ≠ 0 :=
-- proof
  S.nondegenerate x


-- created on 2026-10-23
-- updated on 2026-12-12
