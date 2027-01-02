import Lemma.Matrix.XEqGetDotGetSoftmaxSubGetDot_AddTS_Slice0MulSub_BandPart_Sub_1.Lt0Sum₁BandPart_Sub_1
import Lemma.Matrix.Lt0Sum.Dvd
import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
open Matrix Int Hyperreal
open scoped Transpose Matrix
attribute [local irreducible] Slice.length
attribute [-instance] instCoeNDArrayMatrix instCoeTorchTensorMatrix instCoeTensorMatrix -- Keep ∞ scalar in the mask instead of broadcasting it to a square matrix.
set_option maxHeartbeats 999999


private lemma unit_start
  {n : ℕ}
-- given
  (i : Fin n) (l : ℕ) :
-- imply
  ((i : ℤ) - l + 1) ⊔ 0 = ((i + 1 - l : ℕ) : ℤ) := by
-- proof
  omega

/-- With the score scaling absorbed into Q, band-masked relative attention uses only the keys
and values in each query's window. The compact relative matrices store the same window
starting at column zero. This is the unit-stride case of [dilated relative attention](?lemma=Matrix.XEqGetDotGetSoftmaxSubGetDot_AddTS_Slice0MulSub_BandPart_Sub_1.Lt0Sum₁BandPart_Sub_1). -/
@[path]
private lemma main
  [NeZero (n : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {d_z : ℕ}
-- given
  (Q K V : ℝ ^ (n × d_z))
  (K' V' : Fin n → ℝ ^ (n × d_z)) :
-- imply
  let β (i : Fin n) : ℕ := i + 1 - l
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      K'[i][(n - 1) ⊓ ((j : ℕ) + β[i])]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos))
  let V'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      V'[i][(n - 1) ⊓ ((j : ℕ) + β[i])]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos))
  have : ∀ i : Fin n, Slice.length ⟨0, (ζ i : ℤ) - β i, 1⟩ (n ⊓ (l + u - 1)) =
      Slice.length ⟨β i, ζ i, 1⟩ n := by
    simpa only [Nat.cast_one, Int.emod_one, unit_start] using
      All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (n := n) (d := 1) (l := l) (u := u)
        (Lt0Sum.Dvd (by simp))
  letI := fun i : Fin n => Fact.mk (this i)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1)) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z)) + ((V' : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝ (K[β[i]:ζ[i]]ᵀ + (K''[i][:ζ[i]-β[i]] : Fin (Slice.length ⟨β[i], ζ[i], 1⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝ (V[β[i]:ζ[i]] + (V''[i][:ζ[i]-β[i]] : Fin (Slice.length ⟨β[i], ζ[i], 1⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ (n × d_z)) := by
-- proof
  have h :=
    XEqGetDotGetSoftmaxSubGetDot_AddTS_Slice0MulSub_BandPart_Sub_1.Lt0Sum₁BandPart_Sub_1
      (d := 1) (l := l) (u := u) (Q := Q) (K := K) (V := V) (K' := K') (V' := V')
      (Lt0Sum.Dvd (by simp))
  intro β ζ K'' V'' hlen
  intro i t
  refine (h i t).trans (XEq.of.Eq ?_)
  dsimp only
  congr! (config := { typeEqs := true })
  all_goals simp [β, K'', V'', GetElem.getElem, unit_start]

/--
For each query, shifting the relative key and value lookups by the window start
gives the same attention output as masking the full score matrix. The score scaling
is absorbed into Q. This is the unit-stride case of [dilated relative attention](?lemma=Matrix.XEqGetDotGetSoftmaxSubGetDot_AddTS_Slice0MulSub_BandPart_Sub_1.Lt0Sum₁BandPart_Sub_1).
-/
@[path]
private lemma clipped
  [NeZero (n : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {d_z k : ℕ}
-- given
  (Q K V : ℝ ^ (n × d_z))
  («w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)) :
-- imply
  let β (i : Fin n) : ℕ := i + 1 - l
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let V' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i)).isLt)
  let K'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^K»[(((k : ℤ) + clip ((j : ℤ) - i + β[i]) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i + β[i])).isLt)
  let V'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^V»[(((k : ℤ) + clip ((j : ℤ) - i + β[i]) (-k) k : ℤ) : ℕ)]'((clipped_index k ((j : ℤ) - i + β[i])).isLt)
  have (i : Fin n) : ((i : ℤ) - l + 1) ⊔ 0 = ((i + 1 - l : ℕ) : ℤ) := by omega
  have : ∀ i : Fin n, Slice.length ⟨0, (ζ i : ℤ) - β i, 1⟩ (n ⊓ (l + u - 1)) =
      Slice.length ⟨β i, ζ i, 1⟩ n := by
    simpa only [Nat.cast_one, Int.emod_one, this] using
      All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (n := n) (d := 1) (l := l) (u := u) (Lt0Sum.Dvd (by simp))
  letI := fun i : Fin n => Fact.mk (this i)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1)) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z)) + ((V' : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝ (K[β[i]:ζ[i]]ᵀ + (K''[i][:(ζ[i] : ℤ)-β[i]] : Fin (Slice.length ⟨β[i], ζ[i], 1⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝ (V[β[i]:ζ[i]] + (V''[i][:(ζ[i] : ℤ)-β[i]] : Fin (Slice.length ⟨β[i], ζ[i], 1⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ (n × d_z)) := by
-- proof
  have h :=
    XEqGetDotGetSoftmaxSubGetDot_AddTS_Slice0MulSub_BandPart_Sub_1.Lt0Sum₁BandPart_Sub_1.stepped_slice
      (d := 1) (l := l) (u := u) (Q := Q) (K := K) (V := V) («w^K» := «w^K») («w^V» := «w^V»)
      (Lt0Sum.Dvd (by simp))
  intro β ζ K' V' K'' V'' unit_start hlen
  intro i t
  refine (h i t).trans (XEq.of.Eq ?_)
  dsimp only
  congr! (config := { typeEqs := true })
  all_goals simp [β, K'', V'', GetElem.getElem, unit_start]

/--
Band-masked relative attention at integer positions \(r\). Each query attends
only inside its band window, and the compact relative matrices store the same
window starting at column zero. Scaling is absorbed into \(Q\). This is the
indexed form of
[the clipped Matrix window lemma](?lemma=Matrix.XEqGetDotGetSoftmaxAddGetDot_AddTS_Slice0MulSubBandPart_Sub_1_Get.clipped).
-/
@[path]
private lemma indexed
  [NeZero (n : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
  {d_z k : ℕ}
  {r : Fin n → ℤ}
-- given
  (Q K V : ℝ ^ (n × d_z))
  («w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)) :
-- imply
  let β (i : Fin n) : ℕ := i + 1 - l
  let ζ (i : Fin n) : ℕ := n ⊓ ((i : ℕ) + u)
  let K' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^K»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n]
      «w^V»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let K'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^K»[(((k : ℤ) + clip (r[(n - 1) ⊓ ((j : ℕ) + β[i])]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V'' (i : Fin n) : ℝ ^ (n ⊓ (l + u - 1) × d_z) :=
    [j < (n ⊓ (l + u - 1))]
      «w^V»[(((k : ℤ) + clip (r[(n - 1) ⊓ ((j : ℕ) + β[i])]'(Nat.lt_of_le_of_lt inf_le_left (Nat.sub_lt (NeZero.pos n) Nat.one_pos)) - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  have (i : Fin n) : ((i : ℤ) - l + 1) ⊔ 0 = ((i + 1 - l : ℕ) : ℤ) := by omega
  have : ∀ i : Fin n, Slice.length ⟨0, (ζ i : ℤ) - β i, 1⟩ (n ⊓ (l + u - 1)) =
      Slice.length ⟨β i, ζ i, 1⟩ n := by
    simpa only [Nat.cast_one, Int.emod_one, this] using
      All_EqLengthS.Lt0Sum₁BandPart_Sub_1 (n := n) (d := 1) (l := l) (u := u) (Lt0Sum.Dvd (by simp))
  letI := fun i : Fin n => Fact.mk (this i)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ ((Kᵀ : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1)) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ (((V : ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z)) + ((V' : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑([i < n]
      ((Q[i] ⬝ (K[β[i]:ζ[i]]ᵀ + (K''[i][:(ζ[i] : ℤ)-β[i]] : Fin (Slice.length ⟨β[i], ζ[i], 1⟩ n) → Fin d_z → ℝ)ᵀ)).softmax ⬝ (V[β[i]:ζ[i]] + (V''[i][:(ζ[i] : ℤ)-β[i]] : Fin (Slice.length ⟨β[i], ζ[i], 1⟩ n) → Fin d_z → ℝ)))) : ℝ* ^ (n × d_z)) := by
-- proof
  intro β ζ K' V' K'' V'' hunit hlen
  have hmain :=
    main
      (n := n) (l := l) (u := u) (d_z := d_z)
      (Q := Q) (K := K) (V := V) (K' := K') (V' := V')
  intro i t
  refine (hmain i t).trans (XEq.of.Eq ?_)
  congr! (config := { typeEqs := true })


-- created on 2021-12-14
-- updated on 2027-01-02
