import Def.Tensor.Tensor.DvdProdS.ListNat


/--
attribute generated:
- [path](?lemma=Tensor.ReshapeCast.eq.Reshape.of.Prod.Eq)
- [comm](?lemma=Tensor.Reshape.eq.ReshapeCast.of.Prod.Eq)
-/
@[path, comm]
private lemma main
  {s s' sᵣ : List ℕ}
-- given
  (h_s : s = s')
  (h : s.prod ∣ sᵣ.prod)
  (X : Tensor α s) :
-- imply
  (cast (congrArg (Tensor α) h_s) X).reshape sᵣ (h_s ▸ h) = X.reshape sᵣ h := by
-- proof
  subst h_s
  rfl

@[path, comm]
private lemma ndarray
  {s s' sᵣ : List ℕ}
-- given
  (h_s : s = s')
  (h : s.prod ∣ sᵣ.prod)
  (X : NDArray α s) :
-- imply
  (cast (congrArg (NDArray α) h_s) X).reshape sᵣ (h_s ▸ h) = X.reshape sᵣ h := by
-- proof
  subst h_s
  rfl


-- created on 2026-07-17
-- updated on 2026-12-11
