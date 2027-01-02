module
public import Lemma.List.GtLength_0.In_CartesianProduct
public import Lemma.List.GtLength_0.GtLengthTake
public import Lemma.List.In_CartesianProduct.In_CartesianProductCons
public import Lemma.List.Lt.In_CartesianProductCons
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
public import Def.Tensor.Tensor_Tail.FinLength
@[expose] public section
open Bool Nat Int List Tensor


/-- [Torch indexing](https://docs.pytorch.org/docs/stable/tensors.html) on `Tensor`: select a prefix of coordinates. -/
def Tensor.getElem (X : Tensor α s) (l : List ℕ) (h : l ∈ (s.take l.length).cartesianProduct) : Tensor α (s.drop l.length) :=
  match l with
  | .nil =>
    X
  | index :: l =>
    have h_pos := GtLength_0.In_CartesianProduct h
    have h_pos := GtLength_0.GtLengthTake h_pos
    have h_in : index :: l ∈ (s[0] :: s.tail.take l.length).cartesianProduct := by rwa [← EqConsGet_0Tail.GtLength_0 h_pos] at h
    have h := In_CartesianProduct.In_CartesianProductCons h_in
    have := Lt.In_CartesianProductCons h_in
    cast (by simp) (getElem (X.get ⟨index, by rwa [Length.eq.Get_0.of.GtLength_0 h_pos X]⟩) l h)

/-- [Torch indexing](https://docs.pytorch.org/docs/stable/tensors.html) on `NDArray`: select a prefix of coordinates. -/
def NDArray.getElem (X : NDArray α s) (l : List ℕ) (h : l ∈ (s.take l.length).cartesianProduct) : NDArray α (s.drop l.length) :=
  match l with
  | .nil =>
    X
  | index :: l =>
    have h_pos := GtLength_0.In_CartesianProduct h
    have h_pos := GtLength_0.GtLengthTake h_pos
    have h_in : index :: l ∈ (s[0] :: s.tail.take l.length).cartesianProduct := by rwa [← EqConsGet_0Tail.GtLength_0 h_pos] at h
    have h := In_CartesianProduct.In_CartesianProductCons h_in
    have := Lt.In_CartesianProductCons h_in
    cast (by simp) (getElem (X.get ⟨index, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray h_pos X]⟩) l h)

/-- [Torch indexing](https://docs.pytorch.org/docs/stable/tensors.html) on `Torch.Tensor`: select a prefix of coordinates. -/
def Torch.Tensor.getElem (X : Torch.Tensor α s) (l : List ℕ) (h : l ∈ (s.take l.length).cartesianProduct) : Torch.Tensor α (s.drop l.length) :=
  match l with
  | .nil =>
    X
  | index :: l =>
    have h_pos := GtLength_0.In_CartesianProduct h
    have h_pos := GtLength_0.GtLengthTake h_pos
    have h_in : index :: l ∈ (s[0] :: s.tail.take l.length).cartesianProduct := by rwa [← EqConsGet_0Tail.GtLength_0 h_pos] at h
    have h := In_CartesianProduct.In_CartesianProductCons h_in
    have := Lt.In_CartesianProductCons h_in
    cast (by simp) (getElem (X.get ⟨index, by cases s <;> simp_all [Torch.Tensor.length]⟩) l h)
