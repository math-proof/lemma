import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.DataAppend.as.AppendDataS
import Lemma.Bool.SEq.is.Eq
import Lemma.List.Eq.EqAppendS.EqLengthS
import Lemma.Vector.Eq.is.ToList
open Tensor Bool Vector List


/--
attribute generated:
- [path](?lemma=Tensor.Append.is.Eq.Eq)
- [comm](?lemma=Tensor.Eq.Eq.is.Append)
- [mp](?lemma=Tensor.Eq.Eq.of.Append)
- [mpr](?lemma=Tensor.Append.of.Eq.Eq)
-/
@[path, comm, mp, mpr]
private lemma main
  {A C : Tensor α (n :: s)}
  {B D : Tensor α (m :: s)} :
-- imply
  Tensor.vstack A B = Tensor.vstack C D ↔ A = C ∧ B = D := by
-- proof
  constructor
  ·
    intro h
    have hd : (Tensor.vstack A B).data = (Tensor.vstack C D).data :=
      EqDataS.of.Eq h
    have hAB := DataAppend.as.AppendDataS A B
    have hCD := DataAppend.as.AppendDataS C D
    have happ : A.data ++ B.data ≃ C.data ++ D.data :=
      hAB.symm.trans ((SEq.of.Eq hd).trans hCD)
    have heq : A.data ++ B.data = C.data ++ D.data := Eq.of.SEq happ
    have hval : A.data.toList ++ B.data.toList = C.data.toList ++ D.data.toList := by
      rw [← List.Vector.toList_append, ← List.Vector.toList_append, heq]
    have hlen : A.data.toList.length = C.data.toList.length := by
      simp [List.Vector.toList]
    constructor
    ·
      apply Eq.of.EqDataS
      exact Eq.of.ToList (Eq.EqAppendS.EqLengthS hlen hval)
    ·
      apply Eq.of.EqDataS
      exact Eq.of.ToList (Eq.EqAppendS.EqLengthS.drop hlen hval)
  ·
    intro ⟨h₀, h₁⟩
    rw [h₀, h₁]

@[path, comm, mp, mpr]
private lemma ndarray
  {A C : NDArray α (n :: s)}
  {B D : NDArray α (m :: s)} :
-- imply
  NDArray.vstack A B = NDArray.vstack C D ↔ A = C ∧ B = D := by
-- proof
  have hdata_inj {t : List ℕ} {X Y : NDArray α t} (h : X.data = Y.data) : X = Y := by
    cases X
    cases Y
    cases h
    rfl
  have hcast_inj {p q : ℕ} (h : p = q) {f g : Fin p → α}
    (hfg : cast (congrArg (fun k => Fin k → α) h) f =
      cast (congrArg (fun k => Fin k → α) h) g) : f = g := by
    subst q
    exact hfg
  constructor
  ·
    intro h
    have hdata := congrArg NDArray.data h
    have hlen : (n :: s).prod + (m :: s).prod = ((n + m) :: s).prod := by
      simp [List.prod_cons, Nat.right_distrib]
    have hAB : cast (congrArg (fun k => Fin k → α) hlen)
        (Fin.append A.data B.data) =
        cast (congrArg (fun k => Fin k → α) hlen)
        (Fin.append C.data D.data) := by
      simpa only [NDArray.vstack] using hdata
    have happ : Fin.append A.data B.data = Fin.append C.data D.data :=
      hcast_inj hlen hAB
    constructor
    ·
      apply hdata_inj (X := A) (Y := C)
      funext i
      simpa only [Fin.append_left] using congrFun happ (Fin.castAdd (m :: s).prod i)
    ·
      apply hdata_inj (X := B) (Y := D)
      funext i
      simpa only [Fin.append_right] using congrFun happ (Fin.natAdd (n :: s).prod i)
  ·
    intro ⟨h₀, h₁⟩
    rw [h₀, h₁]


-- created on 2020-08-28
-- updated on 2026-12-12
