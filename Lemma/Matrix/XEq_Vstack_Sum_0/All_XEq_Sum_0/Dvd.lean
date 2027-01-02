import Instance.Transpose.Tensor.Tensor
import Def.Tensor.Tensor_Set.Nat.FinLength
import Syntax.Term.Get_Slice_Slice
import Lemma.Matrix.XEq_Vstack_Sum_0.All_XEq_Sum_0
open Matrix Hyperreal
open scoped Matrix Transpose Matrix.BatchSlice
set_option maxHeartbeats 800000
attribute [-instance] instCoeNDArrayMatrix instCoeTorchTensorNil instCoeNDArrayTorchTensor instCoeBroadcastNDArray instCoeMatrixNDArray instCoeTensorMatrix


private lemma shape
  {g h : ℕ} {s : List ℕ}
-- given
  (h₀ : g ∣ h) :
-- imply
  (((g :: s).insertIdx 1 1).set 1 (h / g * 1)).prod ∣ (h :: s).prod := by
-- proof
  simp [← Nat.mul_assoc, Nat.mul_div_cancel' h₀]

private lemma expand_heads
  {g h : ℕ} {s : List ℕ}
-- given
  (h₀ : g ∣ h)
  (X : Torch.Tensor α (g :: s)) (i : Fin h) (j : s.Size) :
-- imply
  (((X[:, _].repeat ⟨1, by simp⟩ (h / g)).reshape (h :: s) (shape h₀))).data (i, j) =
    X.data ((Fin.cast (Nat.mul_div_cancel' h₀).symm i).divNat, j) := by
-- proof
  apply congrArg X.data
  apply (List.equivFin (g :: s)).injective
  rw [Equiv.apply_symm_apply]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  apply Fin.ext
  let x := (s.equivFin j).val
  let y := x + s.prod * i.val
  let k := h / g
  let u := y % (g * (k * 1 * s.prod))
  change ((u % (k * (1 * s.prod)) % (1 * s.prod) + 1 * s.prod * (u / (k * (1 * s.prod)))) % (g * s.prod)) =
    x + s.prod * (i.val / k)
  have hx : x < s.prod := (s.equivFin j).isLt
  have hy : y < h * s.prod := ((h :: s).equivFin (i, j)).isLt
  have hk : g * k = h := Nat.mul_div_cancel' h₀
  have hz : x + s.prod * (i.val / k) < g * s.prod :=
    ((g :: s).equivFin ((Fin.cast hk.symm i).divNat, j)).isLt
  have hp := Nat.zero_lt_of_lt hx
  unfold u
  simp only [Nat.mul_one, Nat.one_mul, ← Nat.mul_assoc, hk, Nat.mod_eq_of_lt hy]
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _), Nat.mul_comm k s.prod, ← Nat.div_div_eq_div_mul]
  unfold y
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mod_eq_of_lt hz]

private lemma expand_batch
  {g h m p : ℕ}
-- given
  (h₀ : g ∣ h)
  (X : Fin g → ℝ ^ (m × p)) :
-- imply
  (((X : ℝ ^ (g × m × p))[:, _].repeat (1 : Fin 4) (h / g)).reshape [h, m, p] (shape h₀)) =
    (fun i : Fin h => X[(Fin.cast (Nat.mul_div_cancel' h₀).symm i).divNat] : ℝ ^ (h × m × p)) := by
-- proof
  apply congrArg (Torch.Tensor.mk (s := [h, m, p]) (α := ℝ))
  funext a
  exact expand_heads h₀ (X : ℝ ^ (g × m × p)) a.1 a.2

private lemma at_one
  {g : ℕ} {s : List ℕ}
-- given
  (X : Torch.Tensor α (g :: s)) (i : Fin g) (j : Fin 1) (k : s.Size) :
-- imply
  X[:, _].data (i, j, k) = X.data (i, k) := by
-- proof
  apply congrArg X.data
  apply (List.equivFin (g :: s)).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  let x := (s.equivFin k).val
  have h : x + s.prod * i.val < g * s.prod := ((g :: s).equivFin (i, k)).isLt
  change (x + s.prod * j.val + 1 * s.prod * i.val) % (g * s.prod) = x + s.prod * i.val
  simp only [j.val_eq_zero, Nat.mul_zero, Nat.add_zero, Nat.one_mul, Nat.mod_eq_of_lt h]

private lemma keys
  {g p : ℕ}
-- given
  (K : Fin g → ℕ → Fin p → ℝ) (k : ℕ) :
-- imply
  K[:, _, :k]ᵀ = (K[:, :k]ᵀ : ℝ ^ (g × p × k))[:, _] := by
-- proof
  apply congrArg (@Torch.Tensor.mk ℝ [g, 1, p, k])
  funext ⟨i, j, a, b, u⟩
  change (K[:, :k] : ℝ ^ (g × k × p))[:, _].data (i, j, b, a, u) =
    (K[:, :k]ᵀ : ℝ ^ (g × p × k))[:, _].data (i, j, a, b, u)
  rw [at_one, at_one]
  rfl

/--
Full-context causal grouped-query attention (GQA) partitions h query heads
into g contiguous groups of equal size. Head i uses KV group ⌊i / (h / g)⌋.
The singleton axis lets repeat copy each KV head consecutively. Reshape then
combines the group and copy axes into the query-head axis.
Each head attends to its group's prefix including the current token.
The projected head outputs sum to the new row, and earlier rows agree
up to infinitesimal error. Queries already include the attention scale.

For a sequence of n tokens and head width p, the shared KV cache stores
2gnp entries per layer. One group gives MQA and one group per head gives MHA.

The [PyTorch reference implementation of scaled_dot_product_attention](https://docs.pytorch.org/docs/stable/generated/torch.nn.functional.scaled_dot_product_attention.html)
uses `repeat_interleave` to produce the same KV head ordering when `enable_gqa=True`.
-/
@[path]
private lemma main
  [NeZero (g : ℕ)]
  {n h p d : ℕ}
  {Z : (n : ℕ) → ℝ ^ (n × d)}
  {Q : Fin h → ℕ → Fin p → ℝ}
  {K V : Fin g → ℕ → Fin p → ℝ}
  {«W^o» : ℝ ^ (h × p × d)}
-- given
  (h₀ : g ∣ h)
  (h₁ : ∀ n, (Z n : ℝ* ^ (n × d)) ≈
    (((((((Q[:, :n] : ℝ ^ (h × n × p)) : ℝ* ^ (h × n × p)) ⬝ ((K[:, _, :n]ᵀ.repeat (1 : Fin 4) (h / g)).reshape [h, p, n] (shape h₀) : ℝ* ^ (h × p × n)) : ℝ* ^ (h × n × n)) - ((((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).tril) * ∞ : ℝ* ^ (n × n)) : ℝ* ^ (h × n × n))).softmax ⬝ ((V[:, _, :n].repeat (1 : Fin 4) (h / g)).reshape [h, n, p] (shape h₀) : ℝ* ^ (h × n × p)) : ℝ* ^ (h × n × p)) ⬝ («W^o» : ℝ* ^ (h × p × d))).sum 0 : ℝ* ^ (n × d))) :
-- imply
  (Z (n + 1) : ℝ* ^ (n + 1 × d)) ≈
    (Z n : ℝ* ^ (n × d)).vstack
      ((((((Q[:, n:n + 1] : ℝ ^ (h × 1 × p)) : ℝ* ^ (h × 1 × p)) ⬝ ((K[:, _, :n + 1]ᵀ.repeat (1 : Fin 4) (h / g)).reshape [h, p, n + 1] (shape h₀) : ℝ* ^ (h × p × n + 1)) : ℝ* ^ (h × 1 × n + 1)).softmax ⬝ ((V[:, _, :n + 1].repeat (1 : Fin 4) (h / g)).reshape [h, n + 1, p] (shape h₀) : ℝ* ^ (h × n + 1 × p)) : ℝ* ^ (h × 1 × p)) ⬝ («W^o» : ℝ* ^ (h × p × d))).sum 0 : ℝ* ^ (1 × d)) := by
-- proof
  conv at h₁ =>
    intro t
    rw [keys K]
    erw [expand_batch h₀ (K[:, :t]ᵀ), expand_batch h₀ V[:, :t]]
  rw [keys K]
  erw [expand_batch h₀ (K[:, :n + 1]ᵀ), expand_batch h₀ V[:, :n + 1]]
  let f (i : Fin h) := (Fin.cast (Nat.mul_div_cancel' h₀).symm i).divNat
  exact XEq_Vstack_Sum_0.All_XEq_Sum_0 (n := n) (Z := Z) (Q := Q) (K := K ∘ f) (V := V ∘ f) («W^o» := «W^o») h₁


-- created on 2026-12-31
-- updated on 2027-01-02
