import Lemma.Matrix.XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGetS
open Hyperreal Matrix Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
Sliding-window attention with lower reach `l` and upper reach `u`.
The masked softmax of `Q Kᵀ` applied to `V` agrees, on every query row,
with the softmax of that query against the keys in the window, applied to the
values in the same window. The window runs from `i - l` through `min(n, i + u + 1)`.
-/
@[path]
private lemma main
  {n d_z l u : ℕ}
-- given
  (Q K V : ℝ ^ (n × d_z)) :
-- imply
  let β (i : Fin n) : ℕ := (i : ℕ) - l
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u + 1)
  (((Q * Kᵀ : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part l u) * ∞).softmax * (V : ℝ* ^ (n × d_z))) ≈
    ↑([i < n] ((Q[i] ᵥ* K[β[i]:ζ[i]]ᵀ).softmax ᵥ* V[β[i]:ζ[i]]) :
        ℝ ^ (n × d_z)) := by
-- proof
  intro β ζ
  refine (XEqMulSoftmaxAdd_MulSub_1Infty_Stack_DivVecMulGetS_SliceGetS (l := l) (u := u)
    (Q * Kᵀ) V).trans (XEq.of.Eq ?_)
  refine congrArg (fun A : ℝ ^ (n × d_z) => (A : ℝ* ^ (n × d_z))) ?_
  ext i a
  let x := Q[i] ᵥ* K[β[i]:ζ[i]]ᵀ
  let Vs := V[β[i]:ζ[i]]
  have hrow :
    (Q * Kᵀ)[i][β[i]:ζ[i]] = x := by
    funext t
    simp only [x, β, ζ, Function.getSliceFin, Matrix.getElem_apply]
    rfl
  change (((Q * Kᵀ)[i][β[i]:ζ[i]].softmax ᵥ* Vs) a) = (x.softmax ᵥ* Vs) a
  rw [hrow]


-- created on 2022-01-01
-- updated on 2027-01-02
