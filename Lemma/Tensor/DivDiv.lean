import Instance.Data.Tensor.Defs.Part2


@[path]
private lemma main
  [DivisionCommMonoid α]
-- given
  (X : Tensor α s)
  (a b : α) :
-- imply
  X / a / b = X / b / a := by
-- proof
  simp [HDiv.hDiv]
  have h_fun : (fun x ↦ Div.div (Div.div x a) b) = (fun x ↦ x / a / b) := by
    simp [HDiv.hDiv]
  simp [h_fun]
  have h_fun : (fun x ↦ Div.div (Div.div x b) a) = (fun x ↦ x / b / a) := by
    simp [HDiv.hDiv]
  simp [h_fun]
  simp [div_div, mul_comm a b]

@[path]
private lemma ndarray
  [DivisionCommMonoid α]
-- given
  (X : NDArray α s)
  (a b : α) :
-- imply
  X / a / b = X / b / a := by
-- proof
  apply congrArg NDArray.mk
  funext i
  change X.data i / a / b = X.data i / b / a
  simp [div_div, mul_comm a b]


-- created on 2025-09-26
-- updated on 2026-11-29
