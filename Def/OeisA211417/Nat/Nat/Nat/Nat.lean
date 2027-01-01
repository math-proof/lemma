module
public import Instance.FC.OeisA211417_supercongruence_solution
@[expose] public section


namespace OeisA211417

noncomputable def blockProd (p k t : ℕ) : ℕ :=
  ∏ i : unitIndex p k, (t * p ^ k + i.val)

end OeisA211417
