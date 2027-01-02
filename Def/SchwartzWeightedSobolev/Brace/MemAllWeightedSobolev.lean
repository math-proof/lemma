module
public import Structure.SchwartzWeightedSobolev.MemAllWeightedSobolev.FunctionEuclideanSpaceRealFin_Complex.WeightedSobolevSpace.All_EqToFunS
public import Def.SobolevEmbedding.Brace.Nat.Nat.All_Any_EqToFun_Fun_MulPowJapaneseBracket.FunctionEuclideanSpaceRealFin_Complex
@[expose] public section


namespace SchwartzWeightedSobolev

/-- The iterated Fréchet derivatives (up to order `k`) of the `Cᵏ` witness of
a Schwartz test function lie in `L²` with respect to Lebesgue measure. -/
def allWeightedSobolevToSchwartz {n : ℕ}
    (w : MemAllWeightedSobolev n) :
    { u : TestFunctions.SchwartzTestFunctionSpace n // u.toFun = w.toFun } := by


  have hf : ∀ k : ℕ, ∃ u : SobolevEmbedding.SobolevSpace n k,
      u.toFun = fun x =>
        (↑(TestFunctions.japaneseBracket n x ^ k) : ℂ) * w.toFun x := by
    intro k
    refine ⟨(w.mem_weighted k).witness, ?_⟩
    funext x
    have hcons := w.consistent k x


    have hne : (↑(TestFunctions.japaneseBracket n x ^ k) : ℂ) ≠ 0 :=
      SobolevEmbedding.japaneseBracket_pow_ne_zero_complex x k
    simp only [WeightedSobolevSpace.toFun] at hcons
    field_simp at hcons ⊢
    exact hcons.symm

  refine ⟨⟨w.toFun, fun j l => ?_⟩, rfl⟩

  let ⟨v, hv⟩ := SobolevEmbedding.weightedSobolev_to_contDiffZeroAtInfty w.toFun hf j l
  refine ⟨⟨v⟩, fun x => ?_⟩

  change w.toFun x = (↑(TestFunctions.japaneseBracket n x ^ l) : ℂ)⁻¹ *
    v.toZeroAtInftyContinuousMap x
  have hv_x : v.toZeroAtInftyContinuousMap x =
    (↑(TestFunctions.japaneseBracket n x ^ l) : ℂ) * w.toFun x := hv x
  rw [hv_x]
  rw [inv_mul_cancel_left₀ (SobolevEmbedding.japaneseBracket_pow_ne_zero_complex x l)]

end SchwartzWeightedSobolev
