import Mathlib
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
open IsDedekindDomain RestrictedProduct NumberField
open scoped Classical AdeleRing
set_option linter.defProp false


noncomputable def AdelicDockPort.finAdeleEval (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    FiniteAdeleRing R K →+* v.adicCompletion K :=
  RestrictedProduct.evalRingHom (fun w : HeightOneSpectrum R => w.adicCompletion K) v

@[simp]
def AdelicDockPort.finAdeleEval_apply (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (a : FiniteAdeleRing R K) :
    AdelicDockPort.finAdeleEval R K v a = a v :=
  RestrictedProduct.evalRingHom_apply _ _ _

def AdelicDockPort.matrix_eq_of_forall_mapMatrix_finAdeleEval_eq
  (R K : Type*) [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {M N : FiniteAdeleRing R K ^ (2 × 2)}
    (h : ∀ w : HeightOneSpectrum R,
      (AdelicDockPort.finAdeleEval R K w).mapMatrix M =
        (AdelicDockPort.finAdeleEval R K w).mapMatrix N) :
    M = N := by
  ext i j w
  have hw := congrFun (congrFun (h w) i) j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
    AdelicDockPort.finAdeleEval_apply] at hw
  rw [hw]

noncomputable def AdelicDockPort.splice (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
    (a : FiniteAdeleRing R K) (t : v.adicCompletion K) :
    FiniteAdeleRing R K :=
  ⟨Function.update (⇑a) v t, (Filter.eventually_cofinite_ne v).mp (a.2.mono fun w hw hne => by
    rw [Function.update_of_ne hne]
    apply hw)⟩

@[simp]
def AdelicDockPort.splice_apply_self (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
    (a : FiniteAdeleRing R K) (t : v.adicCompletion K) :
    AdelicDockPort.splice R K v a t v = t := by
  show Function.update (⇑a) v t v = t
  simp

def AdelicDockPort.splice_apply_of_ne (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
    (a : FiniteAdeleRing R K) (t : v.adicCompletion K)
    {w : HeightOneSpectrum R} (h : w ≠ v) :
    AdelicDockPort.splice R K v a t w = a w := by
  show Function.update (⇑a) v t w = a w
  simp [Function.update_of_ne h]

noncomputable def AdelicDockPort.localMat (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (g : v.adicCompletion K ^ (2 × 2)) :
    FiniteAdeleRing R K ^ (2 × 2) :=
  Matrix.of fun i j =>
    AdelicDockPort.splice R K v
      ((1 : FiniteAdeleRing R K ^ (2 × 2)) i j) (g i j)

def AdelicDockPort.localMat_apply_self (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (g : v.adicCompletion K ^ (2 × 2))
    (i j : Fin 2) :
    AdelicDockPort.localMat R K v g i j v = g i j := by
  simp [AdelicDockPort.localMat]

def AdelicDockPort.localMat_apply_of_ne (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (g : v.adicCompletion K ^ (2 × 2))
    (i j : Fin 2) {w : HeightOneSpectrum R} (h : w ≠ v) :
    AdelicDockPort.localMat R K v g i j w =
      (1 : w.adicCompletion K ^ (2 × 2)) i j := by
  simp only [AdelicDockPort.localMat, Matrix.of_apply,
    AdelicDockPort.splice_apply_of_ne R K v _ _ h]
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> rfl

def AdelicDockPort.mapMatrix_localMat_self (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (g : v.adicCompletion K ^ (2 × 2)) :
    (AdelicDockPort.finAdeleEval R K v).mapMatrix (AdelicDockPort.localMat R K v g) = g := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, AdelicDockPort.finAdeleEval_apply,
    AdelicDockPort.localMat_apply_self]

def AdelicDockPort.mapMatrix_localMat_of_ne (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (v : HeightOneSpectrum R) (g : v.adicCompletion K ^ (2 × 2))
    {w : HeightOneSpectrum R} (h : w ≠ v) :
    (AdelicDockPort.finAdeleEval R K w).mapMatrix (AdelicDockPort.localMat R K v g) = 1 := by
  ext i j
  simp [RingHom.mapMatrix_apply, Matrix.map_apply, AdelicDockPort.finAdeleEval_apply,
    AdelicDockPort.localMat_apply_of_ne R K v g i j h]

def AdelicDockPort.localMat_one (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
    AdelicDockPort.localMat R K v 1 = 1 := by
  refine AdelicDockPort.matrix_eq_of_forall_mapMatrix_finAdeleEval_eq R K fun w => ?_
  if hw : w = v then
    subst hw
    rw [AdelicDockPort.mapMatrix_localMat_self, map_one]
  else
    rw [AdelicDockPort.mapMatrix_localMat_of_ne R K v _ hw, map_one]

def AdelicDockPort.localMat_mul (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
    (g h : v.adicCompletion K ^ (2 × 2)) :
    AdelicDockPort.localMat R K v (g * h) =
      AdelicDockPort.localMat R K v g * AdelicDockPort.localMat R K v h := by
  refine AdelicDockPort.matrix_eq_of_forall_mapMatrix_finAdeleEval_eq R K fun w => ?_
  if hw : w = v then
    subst hw
    rw [map_mul, AdelicDockPort.mapMatrix_localMat_self,
      AdelicDockPort.mapMatrix_localMat_self, AdelicDockPort.mapMatrix_localMat_self]
  else
    rw [map_mul, AdelicDockPort.mapMatrix_localMat_of_ne R K v _ hw,
      AdelicDockPort.mapMatrix_localMat_of_ne R K v _ hw,
      AdelicDockPort.mapMatrix_localMat_of_ne R K v _ hw, mul_one]

noncomputable def AdelicDockPort.localEmbed (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) :
  GL (Fin 2) (v.adicCompletion K) →* GL (Fin 2) (FiniteAdeleRing R K) where
  toFun g :=
    { val := AdelicDockPort.localMat R K v g
      inv := AdelicDockPort.localMat R K v
        ((g⁻¹ : GL (Fin 2) (v.adicCompletion K)) : Matrix _ _ _)
      val_inv := by
        rw [← AdelicDockPort.localMat_mul, Units.mul_inv, AdelicDockPort.localMat_one]
      inv_val := by
        rw [← AdelicDockPort.localMat_mul, Units.inv_mul, AdelicDockPort.localMat_one] }
  map_one' := Units.ext <| by
    simp only [Units.val_one]
    apply AdelicDockPort.localMat_one
  map_mul' g h := Units.ext <| by
    simp only [Units.val_mul]
    apply AdelicDockPort.localMat_mul

noncomputable def AdelicDockPort.adeleArch (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] :
    AdeleRing R K →+* InfiniteAdeleRing K where
  toFun := Prod.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
def AdelicDockPort.adeleArch_apply (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (a : AdeleRing R K) : AdelicDockPort.adeleArch R K a = a.1 := rfl

noncomputable def AdelicDockPort.adeleFin (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] :
    AdeleRing R K →+* FiniteAdeleRing R K where
  toFun := Prod.snd
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
def AdelicDockPort.adeleFin_apply (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (a : AdeleRing R K) : AdelicDockPort.adeleFin R K a = a.2 := rfl

def AdelicDockPort.matrix_eq_of_mapMatrix_arch_fin_eq (R K : Type*) [CommRing R]
  [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    {M N : AdeleRing R K ^ (2 × 2)}
    (h₁ : (AdelicDockPort.adeleArch R K).mapMatrix M =
      (AdelicDockPort.adeleArch R K).mapMatrix N)
    (h₂ : (AdelicDockPort.adeleFin R K).mapMatrix M =
      (AdelicDockPort.adeleFin R K).mapMatrix N) :
    M = N := by
  ext i j
  have hw₁ := congrFun (congrFun h₁ i) j
  have hw₂ := congrFun (congrFun h₂ i) j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AdelicDockPort.adeleArch_apply,
    AdelicDockPort.adeleFin_apply] at hw₁ hw₂
  apply Prod.ext hw₁ hw₂

noncomputable def AdelicDockPort.finMat (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (g : FiniteAdeleRing R K ^ (2 × 2)) :
    AdeleRing R K ^ (2 × 2) :=
  fun i j => ((1 : InfiniteAdeleRing K ^ (2 × 2)) i j, g i j)

def AdelicDockPort.mapMatrix_arch_finMat (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (g : FiniteAdeleRing R K ^ (2 × 2)) :
    (AdelicDockPort.adeleArch R K).mapMatrix (AdelicDockPort.finMat R K g) = 1 := by
  ext i j
  rfl

def AdelicDockPort.mapMatrix_fin_finMat (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
    (g : FiniteAdeleRing R K ^ (2 × 2)) :
    (AdelicDockPort.adeleFin R K).mapMatrix (AdelicDockPort.finMat R K g) = g := by
  ext i j
  rfl

def AdelicDockPort.finMat_one (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] :
    AdelicDockPort.finMat R K 1 = 1 := by
  refine AdelicDockPort.matrix_eq_of_mapMatrix_arch_fin_eq R K ?_ ?_
  · rw [AdelicDockPort.mapMatrix_arch_finMat, map_one]
  · rw [AdelicDockPort.mapMatrix_fin_finMat, map_one]

def AdelicDockPort.finMat_mul (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (g h : FiniteAdeleRing R K ^ (2 × 2)) :
    AdelicDockPort.finMat R K (g * h) =
      AdelicDockPort.finMat R K g * AdelicDockPort.finMat R K h := by
  refine AdelicDockPort.matrix_eq_of_mapMatrix_arch_fin_eq R K ?_ ?_
  · rw [map_mul, AdelicDockPort.mapMatrix_arch_finMat,
    AdelicDockPort.mapMatrix_arch_finMat, AdelicDockPort.mapMatrix_arch_finMat, mul_one]
  · rw [map_mul, AdelicDockPort.mapMatrix_fin_finMat,
    AdelicDockPort.mapMatrix_fin_finMat, AdelicDockPort.mapMatrix_fin_finMat]

noncomputable def AdelicDockPort.finEmbed (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] :
  GL (Fin 2) (FiniteAdeleRing R K) →* GL (Fin 2) (AdeleRing R K) where
  toFun g :=
    { val := AdelicDockPort.finMat R K g
      inv := AdelicDockPort.finMat R K
        ((g⁻¹ : GL (Fin 2) (FiniteAdeleRing R K)) : Matrix _ _ _)
      val_inv := by
        rw [← AdelicDockPort.finMat_mul, Units.mul_inv, AdelicDockPort.finMat_one]
      inv_val := by
        rw [← AdelicDockPort.finMat_mul, Units.inv_mul, AdelicDockPort.finMat_one] }
  map_one' := Units.ext <| by
    simp only [Units.val_one]
    apply AdelicDockPort.finMat_one
  map_mul' g h := Units.ext <| by
    simp only [Units.val_mul]
    apply AdelicDockPort.finMat_mul

open AdelicDockPort

@[simp]
lemma AdelicDockPort.coe_localEmbed (R K : Type*) [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)
    (g : GL (Fin 2) (v.adicCompletion K)) :
  ((localEmbed R K v g : GL (Fin 2) (FiniteAdeleRing R K)) : Matrix _ _ _) =
    localMat R K v g :=
  rfl

/--
[AdelicDock_finEmbed_localEmbed_comm_of_ne](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AdelicDock_finEmbed_localEmbed_comm_of_ne.lean)
-/
@[path]
private lemma main
  [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {v w : HeightOneSpectrum R}
  {x : GL (Fin 2) (v.adicCompletion K)}
  {y : GL (Fin 2) (w.adicCompletion K)}
-- given
  (h : v ≠ w) :
-- imply
  finEmbed R K (localEmbed R K v x) * finEmbed R K (localEmbed R K w y) =
    finEmbed R K (localEmbed R K w y) * finEmbed R K (localEmbed R K v x) := by
-- proof
  rw [← map_mul (finEmbed R K), ← map_mul (finEmbed R K)]
  congr 1
  refine Units.ext ?_
  simp only [Units.val_mul, coe_localEmbed]
  refine matrix_eq_of_forall_mapMatrix_finAdeleEval_eq R K fun u => ?_
  rw [map_mul, map_mul]
  if huv : u = v then
    subst huv
    rw [mapMatrix_localMat_self, mapMatrix_localMat_of_ne R K w _ h, mul_one, one_mul]
  else if huw : u = w then
    subst huw
    rw [mapMatrix_localMat_self, mapMatrix_localMat_of_ne R K v _ huv, mul_one, one_mul]
  else
    rw [mapMatrix_localMat_of_ne R K v _ huv, mapMatrix_localMat_of_ne R K w _ huw]


-- created on 2026-10-09
-- updated on 2026-12-20
