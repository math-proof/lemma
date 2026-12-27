module
public import Instance.v1.Atlas.TensorCategories.code.QuantumSl2Concrete.Part5
public import Theorem.v1.Atlas.TensorCategories.code.QBinomial.Part2
public import Def.v1.Atlas.TensorCategories.code.QuantumSl2Instance.Part2
@[expose] public section
open Coalgebra HopfAlgebra SmallQuantumSl2
open scoped TensorProduct


namespace SmallQuantumSl2Instance

/-- Auxiliary structural axioms packaging the existence of an antipode and the
coassociativity / counitality / Hopf-algebra axioms for the candidate `comulHomAux`,
`counitHomAux` on the small quantum group. -/
class QuantumSl2StructuralAxioms (n : ℕ) (k : Type*) [Field k] (q : k)
    [QuantumSl2Hypotheses n k q] : Prop where
  antipode_exists :
    ∃ (S : SmallQuantumSl2Alg n k q →ₗ[k] SmallQuantumSl2Alg n k q),
      S (SmallQuantumSl2Alg.K n k q) = SmallQuantumSl2Alg.Kinv n k q ∧
      S (SmallQuantumSl2Alg.E n k q) =
        -(SmallQuantumSl2Alg.E n k q * SmallQuantumSl2Alg.Kinv n k q) ∧
      S (SmallQuantumSl2Alg.F n k q) =
        -(SmallQuantumSl2Alg.K n k q * SmallQuantumSl2Alg.F n k q)
  coassoc :
    (Algebra.TensorProduct.assoc k k k
      (SmallQuantumSl2Alg n k q) (SmallQuantumSl2Alg n k q)
      (SmallQuantumSl2Alg n k q)).toAlgHom.comp
      ((Algebra.TensorProduct.map (comulHomAux n k q) (AlgHom.id k _)).comp
        (comulHomAux n k q)) =
    (Algebra.TensorProduct.map (AlgHom.id k _) (comulHomAux n k q)).comp
      (comulHomAux n k q)
  rTensor_counit :
    (Algebra.TensorProduct.map (counitHomAux n k q) (AlgHom.id k _)).comp
      (comulHomAux n k q) =
    (Algebra.TensorProduct.lid k (SmallQuantumSl2Alg n k q)).symm.toAlgHom
  lTensor_counit :
    (Algebra.TensorProduct.map (AlgHom.id k _) (counitHomAux n k q)).comp
      (comulHomAux n k q) =
    (Algebra.TensorProduct.rid k k (SmallQuantumSl2Alg n k q)).symm.toAlgHom
  hopf_right :
    ∀ (S : SmallQuantumSl2Alg n k q →ₗ[k] SmallQuantumSl2Alg n k q),
      S (SmallQuantumSl2Alg.K n k q) = SmallQuantumSl2Alg.Kinv n k q →
      S (SmallQuantumSl2Alg.E n k q) =
        -(SmallQuantumSl2Alg.E n k q * SmallQuantumSl2Alg.Kinv n k q) →
      S (SmallQuantumSl2Alg.F n k q) =
        -(SmallQuantumSl2Alg.K n k q * SmallQuantumSl2Alg.F n k q) →
      LinearMap.mul' k (SmallQuantumSl2Alg n k q) ∘ₗ
        LinearMap.rTensor _ S ∘ₗ (comulHomAux n k q).toLinearMap =
      Algebra.linearMap k _ ∘ₗ (counitHomAux n k q).toLinearMap
  hopf_left :
    ∀ (S : SmallQuantumSl2Alg n k q →ₗ[k] SmallQuantumSl2Alg n k q),
      S (SmallQuantumSl2Alg.K n k q) = SmallQuantumSl2Alg.Kinv n k q →
      S (SmallQuantumSl2Alg.E n k q) =
        -(SmallQuantumSl2Alg.E n k q * SmallQuantumSl2Alg.Kinv n k q) →
      S (SmallQuantumSl2Alg.F n k q) =
        -(SmallQuantumSl2Alg.K n k q * SmallQuantumSl2Alg.F n k q) →
      LinearMap.mul' k (SmallQuantumSl2Alg n k q) ∘ₗ
        LinearMap.lTensor _ S ∘ₗ (comulHomAux n k q).toLinearMap =
      Algebra.linearMap k _ ∘ₗ (counitHomAux n k q).toLinearMap

end SmallQuantumSl2Instance
