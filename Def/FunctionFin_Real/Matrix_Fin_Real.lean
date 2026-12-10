module
public import Def.FunctionFin_Real.Matrix_Fin_Real.FunctionFinS.FunctionFinS
public import Def.Fin.FinAdd
@[expose] public section


namespace Function

/--
Hugging Face `rotate_half` matrix: planes are `(t, t + d)`.

\[
\begin{pmatrix}
\cos\theta & -\sin\theta \\
\sin\theta & \cos\theta
\end{pmatrix}
\]
on each pair, written as the four blocks of shape `d × d`.

Field-notation form on a plain row `θ : Fin d → ℝ`, so `θ[i].rotary` works when a matrix row is
a plain function.
-/
noncomputable def rotary {d : ℕ} (θ : Fin d → ℝ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  θ.rotaryOn (Fin.castAdd d) (Fin.natAdd d)

/--
Su et al. interleaved rotary matrix: planes are `(2t, 2t + 1)`.

Field-notation form on a plain row `θ : Fin d → ℝ`, so `θ[i].rotary'` works when a matrix row is
a plain function.
-/
noncomputable def rotary' {d : ℕ} (θ : Fin d → ℝ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  θ.rotaryOn Fin.stepEven Fin.stepOdd

end Function
