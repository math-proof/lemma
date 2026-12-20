module
public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.TypeStar
public import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
public import Theorem.GetElem.EqGet.Fin.FunctionFin
public import Lemma.MvPolynomial.MapRothMvHasse.eq.RothMvHasse_Map.MvPolynomialFin.RothMvIndex
open MathlibExt.NumberTheory.RothAuxiliary Fin MvPolynomial


/--
[rothHasseDet_map](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  [CommRing R] [CommRing S]
  {m k : ℕ}
-- given
  (f : R →+* S)
  (P : MvPolynomial (Fin m) R) (u v : Fin k → RothMvIndex m) :
-- imply
  (rothHasseDet P u v).map f =
    rothHasseDet (P.map f) u v := by
-- proof
  classical
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin m) R) :=
    fun s t ↦ rothMvHasse (u[s] + v[t]) P
  unfold rothHasseDet
  change MvPolynomial.map f M.det = _
  rw [RingHom.map_det]
  congr 1
  funext s t
  exact MapRothMvHasse.eq.RothMvHasse_Map.MvPolynomialFin.RothMvIndex f (u[s] + v[t]) P


-- created on 2026-10-21
-- updated on 2026-12-07
