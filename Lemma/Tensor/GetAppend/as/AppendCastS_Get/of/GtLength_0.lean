import Lemma.Tensor.DataAppend.as.OfVectorMap₂_CastS_ToVector.of.GtLength_0
import Lemma.Tensor.GetOfVector.eq.Get
import Lemma.Vector.GetMap₂.eq.BFnGetS
open Tensor List Vector


/--
attribute generated:
- [path](?lemma=Tensor.GetAppend.as.AppendCastS_Get.of.GtLength_0)
- [fin](?lemma=Tensor.GetAppend.as.AppendCastS_Get.of.GtLength_0.fin)
- [cast](?lemma=Tensor.GetAppend.eq.Cast_AppendCastS_Get.of.GtLength_0)
- [cast.fin](?lemma=Tensor.GetAppend.eq.Cast_AppendCastS_Get.of.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
-- given
  (h : b.length > 0)
  (A : Tensor α (b ++ m :: s))
  (B : Tensor α (b ++ n :: s))
  (i : Fin b[0]) :
-- imply
  have : i < A.length := by simp_all [Length.eq.Get_0.of.GtLength_0]
  have : i < B.length := by simp_all [Length.eq.Get_0.of.GtLength_0]
  have h_s : (b ++ m :: s).tail = b.tail ++ m :: s := by grind
  have h_s' : (b ++ n :: s).tail = b.tail ++ n :: s := by grind
  (A ++ B)[i]'(by simp_all [Length.eq.Get_0.of.GtLength_0]) ≃ cast (congrArg (Tensor α) h_s) A[i] ++ cast (congrArg (Tensor α) h_s') B[i] := by
-- proof
  simp only [GetElem.getElem]
  cases b with
  | nil =>
    contradiction
  | cons b₀ b =>
    rw [DataAppend.eq.Cast_OfVectorMap₂_CastS_ToVector.of.GtLength_0 h]
    simp
    let A' : List.Vector (Tensor α (b ++ m :: s)) ((b₀ :: b ++ m :: s).headD 1) := A.toVector
    let B' : List.Vector (Tensor α (b ++ n :: s)) ((b₀ :: b ++ n :: s).headD 1) := B.toVector
    erw [GetOfVector.eq.Get.fin (Vector.map₂ HAppend.hAppend A' B')]
    simp [A', B']
    erw [GetMap₂.eq.BFnGetS.fin]
    have := GetToVector.eq.Get.fin (X := A) i
    simp at this
    erw [this]
    have := GetToVector.eq.Get.fin (X := B) i
    simp at this
    erw [this]
    rfl

@[path, cast]
private lemma ndarray
-- given
  (h : b.length > 0)
  (A : NDArray α (b ++ m :: s))
  (B : NDArray α (b ++ n :: s))
  (i : Fin b[0]) :
-- imply
  have : i < A.length := by simp_all [Length.eq.Get_0.of.GtLength_0.ndarray]
  have : i < B.length := by simp_all [Length.eq.Get_0.of.GtLength_0.ndarray]
  have h_s : (b ++ m :: s).tail = b.tail ++ m :: s := by grind
  have h_s' : (b ++ n :: s).tail = b.tail ++ n :: s := by grind
  (A ++ B)[i]'(by simp_all [Length.eq.Get_0.of.GtLength_0.ndarray]) ≃ cast (congrArg (NDArray α) h_s) A[i] ++ cast (congrArg (NDArray α) h_s') B[i] := by
-- proof
  simp only [GetElem.getElem]
  cases b with
  | nil =>
    contradiction
  | cons b₀ b =>
    have hAB := DataAppend.as.OfVectorMap₂_CastS_ToVector.of.GtLength_0.ndarray h A B
    have hAB' : A ++ B ≃ NDArray.OfVector (Function.map₂
        (cast (by grind) A.toVector : Fin b₀ → NDArray α (b ++ m :: s)) HAppend.hAppend
        (cast (by grind) B.toVector : Fin b₀ → NDArray α (b ++ n :: s))) := hAB
    have hEq : A ++ B = NDArray.OfVector (Function.map₂
        (cast (by grind) A.toVector : Fin b₀ → NDArray α (b ++ m :: s)) HAppend.hAppend
        (cast (by grind) B.toVector : Fin b₀ → NDArray α (b ++ n :: s))) :=
      (Bool.SEq.is.Eq _ _).mp hAB'
    rw [hEq]
    have h1 := GetOfVector.eq.Get.ndarray (Function.map₂
        (cast (by grind) A.toVector : Fin b₀ → NDArray α (b ++ m :: s)) HAppend.hAppend
        (cast (by grind) B.toVector : Fin b₀ → NDArray α (b ++ n :: s))) i
    simp only [GetElem.getElem] at h1
    rw [h1]
    simp only [Function.map₂]
    have hA := GetToVector.eq.Get.ndarray (X := A) i
    simp only [GetElem.getElem] at hA
    have hB := GetToVector.eq.Get.ndarray (X := B) i
    simp only [GetElem.getElem] at hB
    have hA' : A.toVector i = A.get i := hA
    have hB' : B.toVector i = B.get i := hB
    let a : NDArray α (b ++ m :: s) := A.toVector i
    let bb : NDArray α (b ++ n :: s) := B.toVector i
    let a' : NDArray α (b ++ m :: s) := A.get i
    let b' : NDArray α (b ++ n :: s) := B.get i
    change SEq (Vector := NDArray α) (n := b ++ (m + n) :: s) (m := b ++ (m + n) :: s)
      (HAppend.hAppend a bb) (HAppend.hAppend a' b')
    rw [show a = a' from hA', show bb = b' from hB']


-- created on 2026-01-10
-- updated on 2026-12-20
