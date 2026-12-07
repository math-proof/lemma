import Lemma.Vector.GetTranspose.eq.Get
open Vector


/--
attribute generated:
- [path](?lemma=Vector.TransposeMul.eq.MulTransposeS)
- [comm](?lemma=Vector.MulTransposeS.eq.TransposeMul)
-/
@[path, comm]
private lemma main
  [Mul α]
-- given
  (a b : List.Vector (List.Vector α n) m) :
-- imply
  (a * b).transpose = a.transpose * b.transpose := by
-- proof
  ext i j
  simp [GetMul.eq.MulGetS.fin]
  simp [GetTranspose.eq.Get.fin]
  simp [GetMul.eq.MulGetS.fin]

@[path, comm]
private lemma Fun
  [Mul α]
-- given
  (a b : Fin m → Fin n → α) :
-- imply
  Matrix.transpose (a * b) =
    (fun j => Matrix.transpose a j) * (fun j => Matrix.transpose b j) := by
-- proof
  funext i j
  rfl


-- created on 2025-12-03
-- updated on 2026-12-07
