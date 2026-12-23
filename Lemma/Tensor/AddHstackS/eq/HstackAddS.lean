import Lemma.Tensor.AddAppendS.eq.AppendAddS
import Lemma.Tensor.GetAdd.eq.AddGetS
import Lemma.Tensor.GetHstack.eq.AppendGetS
open Tensor
set_option maxHeartbeats 200000


/--
attribute generated:
- [path](?lemma=Tensor.AddHstackS.eq.HstackAddS)
- [comm](?lemma=Tensor.HstackAddS.eq.AddHstackS)
-/
@[path, comm]
private lemma main
  [Add α]
-- given
  (A C : Tensor α [d, n])
  (B D : Tensor α [d, m]) :
-- imply
  A.hstack B + C.hstack D = (A + C).hstack (B + D) := by
-- proof
  have hAB : A.hstack B = [i < d] (Tensor.vstack (id (α := Tensor α [n]) A[i]) (id (α := Tensor α [m]) B[i])) := by
    apply Eq.of.All_EqGetS.fin
    intro i
    exact (GetHstack.eq.AppendGetS A B i).trans
      (EqGetStack.fin (fun i : Fin d => Tensor.vstack (id (α := Tensor α [n]) A[i]) (id (α := Tensor α [m]) B[i])) i).symm
  have hCD : C.hstack D = [i < d] (Tensor.vstack (id (α := Tensor α [n]) C[i]) (id (α := Tensor α [m]) D[i])) := by
    apply Eq.of.All_EqGetS.fin
    intro i
    exact (GetHstack.eq.AppendGetS C D i).trans
      (EqGetStack.fin (fun i : Fin d => Tensor.vstack (id (α := Tensor α [n]) C[i]) (id (α := Tensor α [m]) D[i])) i).symm
  have hAD : (A + C).hstack (B + D) = [i < d] (Tensor.vstack (id (α := Tensor α [n]) (A + C)[i]) (id (α := Tensor α [m]) (B + D)[i])) := by
    apply Eq.of.All_EqGetS.fin
    intro i
    exact (GetHstack.eq.AppendGetS (A + C) (B + D) i).trans
      (EqGetStack.fin (fun i : Fin d => Tensor.vstack (id (α := Tensor α [n]) (A + C)[i]) (id (α := Tensor α [m]) (B + D)[i])) i).symm
  rw [hAB, hCD, hAD]
  have hadd :
    [i < d] Tensor.vstack (id (α := Tensor α [n]) A[i]) (id (α := Tensor α [m]) B[i]) + [i < d] Tensor.vstack (id (α := Tensor α [n]) C[i]) (id (α := Tensor α [m]) D[i]) =
    [i < d] (Tensor.vstack (id (α := Tensor α [n]) A[i]) (id (α := Tensor α [m]) B[i]) + Tensor.vstack (id (α := Tensor α [n]) C[i]) (id (α := Tensor α [m]) D[i])) := by
    apply Eq.of.All_EqGetS.fin
    intro i
    exact (GetAdd.eq.AddGetS.fin
      ([i < d] (Tensor.vstack (id (α := Tensor α [n]) A[i]) (id (α := Tensor α [m]) B[i])))
      ([i < d] (Tensor.vstack (id (α := Tensor α [n]) C[i]) (id (α := Tensor α [m]) D[i]))) i).trans ((congrArg₂ HAdd.hAdd
      (EqGetStack.fin (fun i : Fin d => Tensor.vstack (id (α := Tensor α [n]) A[i]) (id (α := Tensor α [m]) B[i])) i)
      (EqGetStack.fin (fun i : Fin d => Tensor.vstack (id (α := Tensor α [n]) C[i]) (id (α := Tensor α [m]) D[i])) i)).trans
      (EqGetStack.fin (fun i : Fin d => Tensor.vstack (id (α := Tensor α [n]) A[i]) (id (α := Tensor α [m]) B[i]) + Tensor.vstack (id (α := Tensor α [n]) C[i]) (id (α := Tensor α [m]) D[i])) i).symm)
  rw [hadd]
  apply Eq.of.All_EqGetS.fin
  intro i
  have hL := EqGetStack.fin
    (fun i : Fin d => Tensor.vstack (id (α := Tensor α [n]) A[i]) (id (α := Tensor α [m]) B[i]) + Tensor.vstack (id (α := Tensor α [n]) C[i]) (id (α := Tensor α [m]) D[i])) i
  have hR := EqGetStack.fin
    (fun i : Fin d => Tensor.vstack (id (α := Tensor α [n]) (A + C)[i]) (id (α := Tensor α [m]) (B + D)[i])) i
  rw [hL, hR]
  have hsum :=
    AddAppendS.eq.AppendAddS
      (A := id (α := Tensor α [n]) A[i])
      (C := id (α := Tensor α [n]) C[i])
      (B := id (α := Tensor α [m]) B[i])
      (D := id (α := Tensor α [m]) D[i])
  have hAC : id (α := Tensor α [n]) (A + C)[i] =
      id (α := Tensor α [n]) A[i] + id (α := Tensor α [n]) C[i] := by
    simp only [id]
    have h := GetAdd.eq.AddGetS.fin A C ⟨i, by simp⟩
    simp [GetElem.getElem] at h ⊢
    exact h
  have hBD : id (α := Tensor α [m]) (B + D)[i] =
      id (α := Tensor α [m]) B[i] + id (α := Tensor α [m]) D[i] := by
    simp only [id]
    have h := GetAdd.eq.AddGetS.fin B D ⟨i, by simp⟩
    simp [GetElem.getElem] at h ⊢
    exact h
  simp only [id] at hsum hAC hBD ⊢
  rw [hsum, hAC, hBD]

@[path, comm]
private lemma ndarray
  [Add α]
-- given
  (A C : NDArray α [d, n])
  (B D : NDArray α [d, m]) :
-- imply
  A.hstack B + C.hstack D = (A + C).hstack (B + D) := by
-- proof
  have hAB : A.hstack B = [i : d] (NDArray.vstack (id (α := NDArray α [n]) A[i]) (id (α := NDArray α [m]) B[i])) := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    exact (GetHstack.eq.AppendGetS.ndarray A B i).trans
      (EqGetStack.ndarray (fun i : Fin d => NDArray.vstack (id (α := NDArray α [n]) A[i]) (id (α := NDArray α [m]) B[i])) i).symm
  have hCD : C.hstack D = [i : d] (NDArray.vstack (id (α := NDArray α [n]) C[i]) (id (α := NDArray α [m]) D[i])) := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    exact (GetHstack.eq.AppendGetS.ndarray C D i).trans
      (EqGetStack.ndarray (fun i : Fin d => NDArray.vstack (id (α := NDArray α [n]) C[i]) (id (α := NDArray α [m]) D[i])) i).symm
  have hAD : (A + C).hstack (B + D) = [i : d] (NDArray.vstack (id (α := NDArray α [n]) (A + C)[i]) (id (α := NDArray α [m]) (B + D)[i])) := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    exact (GetHstack.eq.AppendGetS.ndarray (A + C) (B + D) i).trans
      (EqGetStack.ndarray (fun i : Fin d => NDArray.vstack (id (α := NDArray α [n]) (A + C)[i]) (id (α := NDArray α [m]) (B + D)[i])) i).symm
  rw [hAB, hCD, hAD]
  have hadd :
    [i : d] NDArray.vstack (id (α := NDArray α [n]) A[i]) (id (α := NDArray α [m]) B[i]) + [i : d] NDArray.vstack (id (α := NDArray α [n]) C[i]) (id (α := NDArray α [m]) D[i]) =
    [i : d] (NDArray.vstack (id (α := NDArray α [n]) A[i]) (id (α := NDArray α [m]) B[i]) + NDArray.vstack (id (α := NDArray α [n]) C[i]) (id (α := NDArray α [m]) D[i])) := by
    apply Eq.of.All_EqGetS.ndarray
    intro i
    exact (GetAdd.eq.AddGetS.ndarray
      ([i : d] (NDArray.vstack (id (α := NDArray α [n]) A[i]) (id (α := NDArray α [m]) B[i])))
      ([i : d] (NDArray.vstack (id (α := NDArray α [n]) C[i]) (id (α := NDArray α [m]) D[i]))) i).trans ((congrArg₂ HAdd.hAdd
      (EqGetStack.ndarray (fun i : Fin d => NDArray.vstack (id (α := NDArray α [n]) A[i]) (id (α := NDArray α [m]) B[i])) i)
      (EqGetStack.ndarray (fun i : Fin d => NDArray.vstack (id (α := NDArray α [n]) C[i]) (id (α := NDArray α [m]) D[i])) i)).trans
      (EqGetStack.ndarray (fun i : Fin d => NDArray.vstack (id (α := NDArray α [n]) A[i]) (id (α := NDArray α [m]) B[i]) + NDArray.vstack (id (α := NDArray α [n]) C[i]) (id (α := NDArray α [m]) D[i])) i).symm)
  rw [hadd]
  apply Eq.of.All_EqGetS.ndarray
  intro i
  have hL := EqGetStack.ndarray
    (fun i : Fin d => NDArray.vstack (id (α := NDArray α [n]) A[i]) (id (α := NDArray α [m]) B[i]) + NDArray.vstack (id (α := NDArray α [n]) C[i]) (id (α := NDArray α [m]) D[i])) i
  have hR := EqGetStack.ndarray
    (fun i : Fin d => NDArray.vstack (id (α := NDArray α [n]) (A + C)[i]) (id (α := NDArray α [m]) (B + D)[i])) i
  refine hL.trans ?_
  refine Eq.trans ?_ hR.symm
  have hsum :=
    AddAppendS.eq.AppendAddS.ndarray
      (A := id (α := NDArray α [n]) A[i])
      (C := id (α := NDArray α [n]) C[i])
      (B := id (α := NDArray α [m]) B[i])
      (D := id (α := NDArray α [m]) D[i])
  have hAC : id (α := NDArray α [n]) (A + C)[i] =
      id (α := NDArray α [n]) A[i] + id (α := NDArray α [n]) C[i] := by
    simp only [id]
    exact GetAdd.eq.AddGetS.ndarray A C ⟨i, by simp⟩
  have hBD : id (α := NDArray α [m]) (B + D)[i] =
      id (α := NDArray α [m]) B[i] + id (α := NDArray α [m]) D[i] := by
    simp only [id]
    exact GetAdd.eq.AddGetS.ndarray B D ⟨i, by simp⟩
  simp only [id, GetElem.fin] at hsum hAC hBD ⊢
  rw [hsum, hAC, hBD]


-- created on 2026-09-01
-- updated on 2026-12-23
