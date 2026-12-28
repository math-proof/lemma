module
public import Theorem.Combinatorics.SimpleGraph.Frucht.Part5
@[expose] public section


noncomputable def MathlibExt.Combinatorics.SimpleGraph.FruchtWanted.graphAutComapEquiv
    {V1 : Type*} {W1 : Type*} (f : V1 ≃ W1)
    (Γ : SimpleGraph W1) : ((Γ.comap ⇑f) ≃g (Γ.comap ⇑f)) ≃* (Γ ≃g Γ) := {
  toFun := graphAutComapToFun f Γ
  invFun := graphAutComapInvFun f Γ
  left_inv := by
    intro σ
    apply RelIso.ext
    intro x
    have h := congrArg (fun p : Equiv.Perm V1 => p x)
      (permCongr_roundtrip_left f σ.toEquiv)
    exact h
  right_inv := by
    intro τ
    apply RelIso.ext
    intro x
    have h := congrArg (fun p : Equiv.Perm W1 => p x)
      (permCongr_roundtrip_right f τ.toEquiv)
    exact h
  map_mul' := by
    intro a b
    apply RelIso.ext
    intro x
    have htrans : (a * b).toEquiv = a.toEquiv * b.toEquiv := by
      apply Equiv.ext
      intro y
      rfl
    show (f.permCongr (a * b).toEquiv) x = _
    rw [htrans, Equiv.permCongr_mul, Equiv.Perm.mul_apply]
    rfl
}
