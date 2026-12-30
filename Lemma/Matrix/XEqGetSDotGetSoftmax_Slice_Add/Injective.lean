import Lemma.Matrix.XEqGetSDotGetSoftmax_Slice_Add.NDArrayReal.Injective
import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
import Instance.Coe.FunctionFin.Tensor
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
open Matrix Hyperreal Int XEqGetSDotGetSoftmax_Slice_Add.NDArrayReal.Injective
open scoped Matrix Transpose
set_option maxHeartbeats 400000


private lemma clipped_entry
  {m n k r : ℕ}
  {d : Fin m → Fin n}
  {w : ℝ ^ (2 * k + 1 × r)}
-- given
  (i : Fin n) (j : Fin m) (a : Fin r) :
-- imply
  let A : ℝ ^ [n × n × r] := [i : n] [j : n] w[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let B : ℝ ^ [n × m × r] := [i : n] [j : m] w[(((k : ℤ) + clip ((d[j] : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  (A : Fin n → ℝ ^ (n × r)) i d[j] a = (B : Fin n → ℝ ^ (m × r)) i j a := by
-- proof
  intro A B
  change A[i][d[j]][a].item = B[i][j][a].item
  unfold A B
  erw [get_stack, get_stack, get_stack, get_stack]
  rfl

/--
Gathering distinct positions preserves masked relative attention up to infinitesimals.
The clipped offsets use the original positions `d[j]` for both keys and values.
Scaling is absorbed into `Q`.
-/
@[path]
private lemma main
  [NeZero (m : ℕ)]
  {n d_z k : ℕ}
  {d : Fin m → Fin n}
  {«w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)}
-- given
  (h : d.Injective)
  (Q K V : ℝ ^ (n × d_z)) :
-- imply
  let K' : ℝ ^ [n × n × d_z] := [i : n] [j : n] «w^K»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' : ℝ ^ [n × n × d_z] := [i : n] [j : n] «w^V»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let K'' : ℝ ^ [n × m × d_z] := [i : n] [j : m] «w^K»[(((k : ℤ) + clip ((d[j] : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V'' : ℝ ^ [n × m × d_z] := [i : n] [j : m] «w^V»[(((k : ℤ) + clip ((d[j] : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  ((((((Q[:, _] : ℝ ^ [n × 1 × d_z]) ⬝ ((Kᵀ : ℝ ^ [n × d_z × n]) + ((K' : Fin n → ℝ ^ (n × d_z))ᵀ : ℝ ^ [n × d_z × n])) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) + (([j < n] (j ∈ Finset.univ.image d : Bool).toNat : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax[:, _] : ℝ* ^ [n × 1 × n]) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ [n × n × d_z]) + (((V' : Fin n → ℝ ^ (n × d_z)) : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ [n × n × d_z])) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑((((((Q[:, _] : ℝ ^ [n × 1 × d_z]) ⬝ ((([j < m] K[d[j]] : ℝ ^ (m × d_z))ᵀ : ℝ ^ [n × d_z × m]) + ((K'' : Fin n → ℝ ^ (m × d_z))ᵀ : ℝ ^ [n × d_z × m])) : Fin n → ℝ ^ (1 × m))[:, 0] : ℝ ^ (n × m)).softmax[:, _] : ℝ ^ [n × 1 × m]) ⬝ ((([j < m] V[d[j]] : ℝ ^ (m × d_z)) : ℝ ^ [n × m × d_z]) + ((V'' : Fin n → ℝ ^ (m × d_z)) : ℝ ^ [n × m × d_z])) : Fin n → ℝ ^ (1 × d_z))[:, 0] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z)) := by
-- proof
  intro K' V' K'' V''
  have hk : (([j : m] K'[:, d[j]]).permute 0 2 : Fin n → ℝ ^ (d_z × m)) = (K'' : Fin n → ℝ ^ (m × d_z))ᵀ := by
    funext i
    ext a j
    exact (gather_entries K' d i j a).1.trans (clipped_entry (d := d) (w := «w^K») i j a)
  have hv : (([j : m] V'[:, d[j]]).permute 0 1 : Fin n → ℝ ^ (m × d_z)) = (V'' : Fin n → ℝ ^ (m × d_z)) := by
    funext i
    ext j a
    exact (gather_entries V' d i j a).2.trans (clipped_entry (d := d) (w := «w^V») i j a)
  rw [← hk, ← hv]
  exact XEqGetSDotGetSoftmax_Slice_Add.NDArrayReal.Injective h Q K V K' V'

private lemma indexed_entry
  {m n k d_z : ℕ}
  {r : Fin n → ℤ}
  {d : Fin m → Fin n}
  {w : ℝ ^ (2 * k + 1 × d_z)}
-- given
  (i : Fin n) (j : Fin m) (a : Fin d_z) :
-- imply
  let A : ℝ ^ [n × n × d_z] := [i : n] [j : n] w[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let B : ℝ ^ [n × m × d_z] := [i : n] [j : m] w[(((k : ℤ) + clip (r[d[j]] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  (A : Fin n → ℝ ^ (n × d_z)) i d[j] a = (B : Fin n → ℝ ^ (m × d_z)) i j a := by
-- proof
  intro A B
  change A[i][d[j]][a].item = B[i][j][a].item
  unfold A B
  erw [get_stack, get_stack, get_stack, get_stack]
  rfl

/--
Gathering distinct indices preserves masked attention with integer position labels.
Keys and values use the original labels at the selected indices before clipping.
The labels may repeat. Scaling is absorbed into `Q`.
-/
@[path]
private lemma indexed
  [NeZero (m : ℕ)]
  {n d_z k : ℕ}
  {d : Fin m → Fin n}
  {r : Fin n → ℤ}
  {«w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)}
-- given
  (h : d.Injective)
  (Q K V : ℝ ^ (n × d_z)) :
-- imply
  let K' : ℝ ^ [n × n × d_z] := [i : n] [j : n] «w^K»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' : ℝ ^ [n × n × d_z] := [i : n] [j : n] «w^V»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let K'' : ℝ ^ [n × m × d_z] := [i : n] [j : m] «w^K»[(((k : ℤ) + clip (r[d[j]] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V'' : ℝ ^ [n × m × d_z] := [i : n] [j : m] «w^V»[(((k : ℤ) + clip (r[d[j]] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  ((((((Q[:, _] : ℝ ^ [n × 1 × d_z]) ⬝ ((Kᵀ : ℝ ^ [n × d_z × n]) + ((K' : Fin n → ℝ ^ (n × d_z))ᵀ : ℝ ^ [n × d_z × n])) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) + (([j < n] (j ∈ Finset.univ.image d : Bool).toNat : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax[:, _] : ℝ* ^ [n × 1 × n]) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ [n × n × d_z]) + (((V' : Fin n → ℝ ^ (n × d_z)) : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ [n × n × d_z])) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑((((((Q[:, _] : ℝ ^ [n × 1 × d_z]) ⬝ ((([j < m] K[d[j]] : ℝ ^ (m × d_z))ᵀ : ℝ ^ [n × d_z × m]) + ((K'' : Fin n → ℝ ^ (m × d_z))ᵀ : ℝ ^ [n × d_z × m])) : Fin n → ℝ ^ (1 × m))[:, 0] : ℝ ^ (n × m)).softmax[:, _] : ℝ ^ [n × 1 × m]) ⬝ ((([j < m] V[d[j]] : ℝ ^ (m × d_z)) : ℝ ^ [n × m × d_z]) + ((V'' : Fin n → ℝ ^ (m × d_z)) : ℝ ^ [n × m × d_z])) : Fin n → ℝ ^ (1 × d_z))[:, 0] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z)) := by
-- proof
  intro K' V' K'' V''
  have hk : (([j : m] K'[:, d[j]]).permute 0 2 : Fin n → ℝ ^ (d_z × m)) = (K'' : Fin n → ℝ ^ (m × d_z))ᵀ := by
    funext i
    ext a j
    exact (gather_entries K' d i j a).1.trans (indexed_entry (r := r) (d := d) (w := «w^K») i j a)
  have hv : (([j : m] V'[:, d[j]]).permute 0 1 : Fin n → ℝ ^ (m × d_z)) = (V'' : Fin n → ℝ ^ (m × d_z)) := by
    funext i
    ext j a
    exact (gather_entries V' d i j a).2.trans (indexed_entry (r := r) (d := d) (w := «w^V») i j a)
  rw [← hk, ← hv]
  exact XEqGetSDotGetSoftmax_Slice_Add.NDArrayReal.Injective h Q K V K' V'


-- created on 2022-01-11
-- updated on 2026-12-30
