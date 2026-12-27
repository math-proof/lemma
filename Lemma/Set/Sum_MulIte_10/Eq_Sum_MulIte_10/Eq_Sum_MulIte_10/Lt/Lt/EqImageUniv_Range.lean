import Initialize.Tactic.Attr.Basic
open Matrix


@[path]
private lemma main
  {n i j : ℕ}
  {x : Fin n → ℕ}
  {p q : Fin n}
-- given
  (h : Finset.univ.image x = Finset.range n)
  (h_i : i < n)
  (h_j : j < n)
  (h_p : (p : ℕ) = ∑ k, (if x k = i then 1 else 0) * (k : ℕ))
  (h_q : (q : ℕ) = ∑ k, (if x k = j then 1 else 0) * (k : ℕ)) :
-- imply
  ∑ k, (if ((Matrix.of fun a b : Fin n => if b = Equiv.swap p q a then (1 : ℕ) else 0) *ᵥ x) k = i then 1 else 0) * (k : ℕ) = ∑ k, (if x k = j then 1 else 0) * (k : ℕ) := by
-- proof
  have hinj : x.Injective := by
    intro a b hab
    apply ((Finset.card_image_iff (s := Finset.univ) (f := x)).mp _ (by simp) (by simp) hab)
    rw [h, Finset.card_range, Finset.card_univ, Fintype.card_fin]
  have hsurj : ∀ v < n, ∃ a, x a = v := fun v hv => by
    have : v ∈ Finset.univ.image x := by
      rw [h]
      exact Finset.mem_range.mpr hv
    simpa using this
  have hidx : ∀ (y : Fin n → ℕ) (a : Fin n) (v : ℕ), y a = v → y.Injective →
      (∑ k, (if y k = v then 1 else 0) * (k : ℕ)) = a := by
    intro y a v ha hy
    rw [Finset.sum_eq_single a]
    · simp [ha]
    ·
      intro b _ hb
      rw [ite_eq_right (fun e => hb (hy (e.trans ha.symm))), zero_mul]
    · simp
  obtain ⟨p0, hp0⟩ := hsurj i h_i
  obtain ⟨q0, hq0⟩ := hsurj j h_j
  have hp' : p = p0 := Fin.ext (by rw [h_p, hidx x p0 i hp0 hinj])
  have hq' : q = q0 := Fin.ext (by rw [h_q, hidx x q0 j hq0 hinj])
  subst hp' hq'
  have hy : ((Matrix.of fun a b : Fin n => if b = Equiv.swap p q a then (1 : ℕ) else 0) *ᵥ x) = fun a => x (Equiv.swap p q a) := by
    funext a
    simp [Matrix.mulVec, dotProduct]
  rw [hy, hidx x q j hq0 hinj]
  exact hidx _ q i (by simp [hp0]) (hinj.comp (Equiv.injective _))


-- created on 2023-06-17
