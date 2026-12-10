module

public import Structure.AutomorphicForm_AdelicLsXi
public import Def.AutomorphicForm_ConstantTerm
public import Structure.NumberField_AdelicLevel

set_option autoImplicit false

open IsDedekindDomain NumberField Matrix

@[expose] public noncomputable section

namespace LanglandsTunnell.CubicInduction

section Carrier

variable (n : ℕ) (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

abbrev AdelicGL : Type _ := Matrix.GeneralLinearGroup (Fin n) (AdeleRing R K)

end Carrier

section Unipotent

variable {A : Type*} [CommRing A]

end Unipotent

section Iota

variable {A K : Type*} [CommRing A] [Field K]

abbrev MirabolicIndex (K : Type*) [Field K] : Type _ :=
  Quotient (QuotientGroup.rightRel (AutomorphicForm.unipotentGL2Hom (R := K)).range)

def embedMat2Aux (M : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 3) (Fin 3) A :=
  !![M 0 0, M 0 1, 0; M 1 0, M 1 1, 0; 0, 0, 1]

private theorem embedMat2Aux_one : embedMat2Aux (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [embedMat2Aux]

private theorem embedMat2Aux_mul (M N : Matrix (Fin 2) (Fin 2) A) :
    embedMat2Aux (M * N) = embedMat2Aux M * embedMat2Aux N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [embedMat2Aux, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]

theorem embedMat2_one_canonical
    (f : Matrix (Fin 2) (Fin 2) A → Matrix (Fin 3) (Fin 3) A)
    (hf : f = embedMat2Aux := by funext M; rfl) : f 1 = 1 := by
  subst f
  exact embedMat2Aux_one

theorem embedMat2_mul_canonical (M N : Matrix (Fin 2) (Fin 2) A)
    (f : Matrix (Fin 2) (Fin 2) A → Matrix (Fin 3) (Fin 3) A)
    (hf : f = embedMat2Aux := by funext x; rfl) :
    f (M * N) = f M * f N := by
  subst f
  exact embedMat2Aux_mul M N

scoped macro "embedMat2_one" : term => do
  let f := Lean.mkIdent `LanglandsTunnell.CubicInduction.embedMat2
  `(embedMat2_one_canonical $f)

scoped macro "embedMat2_mul" : term => do
  let f := Lean.mkIdent `LanglandsTunnell.CubicInduction.embedMat2
  `(embedMat2_mul_canonical (f := $f))

end Iota

section LocalCompact

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)

theorem valued_one_entry_le3 (i j : Fin 3) :
    Valued.v ((1 : Matrix (Fin 3) (Fin 3) (v.adicCompletion K)) i j) ≤ 1 := by
  by_cases h : i = j
  · subst h
    rw [Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne h, map_zero]
    exact zero_le

theorem valued_mul_apply_le3 {C : WithZero (Multiplicative ℤ)}
    {a b : Matrix (Fin 3) (Fin 3) (v.adicCompletion K)} {i j : Fin 3}
    (ha : ∀ l, Valued.v (a i l) ≤ C) (hb : ∀ l, Valued.v (b l j) ≤ 1) :
    Valued.v ((a * b) i j) ≤ C := by
  have hterm : ∀ l, Valued.v (a i l * b l j) ≤ C := fun l => by
    rw [map_mul]
    calc Valued.v (a i l) * Valued.v (b l j) ≤ Valued.v (a i l) * 1 :=
          mul_le_mul_right (hb l) _
      _ = Valued.v (a i l) := mul_one _
      _ ≤ C := ha l
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (hterm 2))
  exact le_trans (Valuation.map_add _ _ _) (max_le (hterm 0) (hterm 1))

end LocalCompact

section Components

variable (ι : Type*) [Fintype ι] [DecidableEq ι]
variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

variable (v : HeightOneSpectrum R)

end Components

section Three

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum R)

end Three

end LanglandsTunnell.CubicInduction
