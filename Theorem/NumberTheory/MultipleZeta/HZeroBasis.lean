module
public import Def.NumberTheory.MultipleZeta.HZeroBasis
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/MultipleZeta/HZeroBasis.lean -/
/-!
# Multiple-zeta word bases

This file records the two substantial basis constructions left after the
proved word-subalgebra interface in
`MathlibExt.NumberTheory.MultipleZeta.WordAlgebra`.
-/
section

namespace MathlibExt.NumberTheory.MultipleZeta.WordAlgebraWanted

open MetaMathlibExt.MultipleZeta

theorem decAux_pos (L : List Bool) :
  ∀ n x : ℕ, x ∈ decAux L n → x > 0 := by
  induction L with
  | nil =>
    intro n x hx
    simp only [decAux] at hx
    if hn : n = 0 then
      simp [hn] at hx
    else
      simp [hn] at hx
      omega
  | cons b t ih =>
    intro n x hx
    cases b with
    | false =>
      simp only [decAux] at hx
      exact ih (n + 1) x hx
    | true =>
      simp only [decAux, List.mem_cons] at hx
      obtain h | hx := hx
      · omega
      · exact ih 0 x hx

theorem rep_append_cons (n : ℕ) (X : List Bool) :
  List.replicate n false ++ false :: X = false :: (List.replicate n false ++ X) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, List.cons_append, ih]

theorem encList_decAux_append_true (L' : List Bool) (n : ℕ) :
  encList (decAux (L' ++ [true]) n) = List.replicate n false ++ (L' ++ [true]) := by
  induction L' generalizing n with
  | nil =>
    simp only [List.nil_append]
    have e1 : decAux ([true] : List Bool) n = [n + 1] := rfl
    rw [e1]
    have e2 : encList [n + 1] = encBlock (n + 1) := by simp [encList]
    rw [e2]
    simp [encBlock]
  | cons b t ih =>
    cases b with
    | false =>
      have e1 : false :: t ++ [true] = false :: (t ++ [true]) := rfl
      rw [e1]
      have e2 : decAux (false :: (t ++ [true])) n = decAux (t ++ [true]) (n + 1) := rfl
      rw [e2, ih, List.replicate_succ, List.cons_append, rep_append_cons]
    | true =>
      have e1 : true :: t ++ [true] = true :: (t ++ [true]) := rfl
      rw [e1]
      have e2 : decAux (true :: (t ++ [true])) n =
        (n + 1) :: decAux (t ++ [true]) 0 := rfl
      rw [e2]
      have e3 : encList ((n + 1) :: decAux (t ++ [true]) 0) =
        encBlock (n + 1) ++ encList (decAux (t ++ [true]) 0) := rfl
      rw [e3, ih]
      simp [encBlock, List.append_assoc]

theorem decAux_append_true_head (M' : List Bool) (n : ℕ) :
  ∃ j r, decAux (M' ++ [true]) n = (n + 1 + j) :: r := by
  induction M' generalizing n with
  | nil =>
    exact ⟨0, decAux [] 0, rfl⟩
  | cons b t ih =>
    cases b with
    | false =>
      have e1 : false :: t ++ [true] = false :: (t ++ [true]) := rfl
      rw [e1]
      have e2 : decAux (false :: (t ++ [true])) n = decAux (t ++ [true]) (n + 1) := rfl
      rw [e2]
      obtain ⟨j, r, hj⟩ := ih (n + 1)
      refine ⟨j + 1, r, ?_⟩
      rw [hj]
      congr 1
      omega
    | true =>
      exact ⟨0, decAux (t ++ [true]) 0, rfl⟩

theorem decAux_replicate (j n : ℕ) (r : List Bool) :
  decAux (List.replicate j false ++ r) n = decAux r (n + j) := by
  induction j generalizing n r with
  | zero => simp
  | succ j ih =>
    rw [List.replicate_succ, List.cons_append]
    have e : decAux (false :: (List.replicate j false ++ r)) n =
      decAux (List.replicate j false ++ r) (n + 1) := rfl
    rw [e, ih]
    congr 1
    omega

theorem decAux_encode (l : List ℕ) (h : ∀ x ∈ l, x > 0) :
  decAux (encList l) 0 = l := by
  induction l with
  | nil => rfl
  | cons k ks ih =>
    have hk : 0 < k := h k (by simp)
    have hks : ∀ x ∈ ks, x > 0 := fun x hx => h x (List.mem_cons_of_mem k hx)
    have e1 : encList (k :: ks) =
      List.replicate (k - 1) false ++ ([true] ++ encList ks) := by
      simp [encList, encBlock, List.append_assoc]
    rw [e1, decAux_replicate]
    have e2 : (0 : ℕ) + (k - 1) = k - 1 := Nat.zero_add _
    rw [e2]
    have e3 : decAux ([true] ++ encList ks) (k - 1) =
      k :: decAux (encList ks) 0 := by
      rw [List.singleton_append]
      change (k - 1 + 1) :: decAux (encList ks) 0 = k :: decAux (encList ks) 0
      rw [Nat.sub_add_cancel hk]
    rw [e3, ih hks]

theorem encList_inj (l l' : List ℕ)
  (h : ∀ x ∈ l, x > 0) (h' : ∀ x ∈ l', x > 0)
  (e : encList l = encList l') : l = l' := by
  have e1 := decAux_encode l h
  have e2 := decAux_encode l' h'
  rw [e] at e1
  exact e1.symm.trans e2

theorem toList_zWordPNat (l : List PNat) :
  FreeMonoid.toList (zWordPNat l) = encList (l.map PNat.val) := by
  induction l with
  | nil => simp [zWordPNat, encList]
  | cons k ks ih =>
    have e : zWordPNat (k :: ks) = hoffmanBlock k * zWordPNat ks := rfl
    rw [e, FreeMonoid.toList_mul, toList_hoffmanBlock, ih]
    simp [encList, encBlock]

theorem toList_zWord (i : Index) :
  FreeMonoid.toList (zWord i) = encList i.entries := by
  have e : zWord i = zWordPNat i.pnatEntries := rfl
  rw [e, toList_zWordPNat, pnatEntries_val]

theorem entries_pos (i : Index) : ∀ x ∈ i.entries, x > 0 := by
  obtain ⟨n, c⟩ := i
  simp only [Index.entries]
  exact fun x hx => c.blocks_pos hx

theorem entries_injective : Function.Injective Index.entries := by
  intro a b h
  obtain ⟨n1, c1⟩ := a
  obtain ⟨n2, c2⟩ := b
  simp only [Index.entries] at h
  have hn : n1 = n2 := by rw [← c1.blocks_sum, ← c2.blocks_sum, h]
  subst hn
  have hc : c1 = c2 := Composition.ext h
  subst hc
  rfl

theorem zWord_injective : Function.Injective zWord := by
  intro a b hab
  have h := congrArg FreeMonoid.toList hab
  rw [toList_zWord, toList_zWord] at h
  exact entries_injective (encList_inj a.entries b.entries (entries_pos a) (entries_pos b) h)

end MathlibExt.NumberTheory.MultipleZeta.WordAlgebraWanted
end
