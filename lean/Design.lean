import TopPredict

/-! Ballots from one label per group. Group i has names H i, a finite abelian group, and
label h i shifts the names of this group. The chosen names come first, then the fillers. Each
position depends on at most one label, so tables of order d only see d labels at a time. -/
noncomputable section
namespace JointRanks.Predict
open Finset Equiv JointRanks.Reading
variable {k f m d : ℕ} {H : Fin k → Type} [∀ i, AddCommGroup (H i)] [∀ i, Fintype (H i)]
    [∀ i, DecidableEq (H i)]

/-- All names: the groups and the fillers. -/
abbrev Names (H : Fin k → Type) (f : ℕ) := (Σ i, H i) ⊕ Fin f

omit [(i : Fin k) → AddCommGroup (H i)] [(i : Fin k) → DecidableEq (H i)] in
theorem names_card : Fintype.card (Names H f) = ∑ i, Fintype.card (H i)+f := by
  rw [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]

/-- The slot of the chosen name of group i is place i, and the fillers follow. -/
theorem slots_exist (hm : ∑ i, Fintype.card (H i)+f = m) : ∃ pos : Names H f ≃ Fin m,
    (∀ i, (pos (.inl ⟨i,0⟩)).val = i.val) ∧ ∀ g : Fin f, (pos (.inr g)).val = k+g.val := by
  classical
  have hk : k+f ≤ m := by
    rw [← hm]
    refine Nat.add_le_add_right ?_ f
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Fintype.card_pos
  let g : Names H f → Fin m := fun s => match s with
    | .inl ⟨i,_⟩ => ⟨i.val,by omega⟩
    | .inr g => ⟨k+g.val,by omega⟩
  let T : Finset (Names H f) := univ.filter fun s => match s with
    | .inl ⟨i,a⟩ => a = 0
    | .inr _ => True
  obtain ⟨e,he⟩ := Finset.exists_equiv_extend_of_card_eq (α:=Names H f) (β:=Fin m) (t:=univ)
    (by rw [names_card,hm]; simp) (s:=T) (f:=g) (subset_univ _) (by
      intro s hs s' hs' h
      simp only [T,coe_filter,mem_univ,true_and,Set.mem_ofPred_eq] at hs hs'
      rcases s with ⟨i,a⟩ | g0 <;> rcases s' with ⟨i',a'⟩ | g0' <;>
        simp only [g,Fin.mk.injEq] at h
      · obtain rfl : i = i' := Fin.ext h
        rw [hs,hs']
      · omega
      · omega
      · rw [show g0 = g0' from Fin.ext (by omega)])
  refine ⟨e.trans (Equiv.subtypeUnivEquiv mem_univ),fun i => ?_,fun g0 => ?_⟩
  · have := he (.inl ⟨i,0⟩) (by simp [T])
    exact congrArg Fin.val this
  · have := he (.inr g0) (by simp [T])
    exact congrArg Fin.val this

/-- Shift every group by its label. -/
def turn (h : ∀ i, H i) : Perm (Names H f) :=
  Equiv.sumCongr (Equiv.sigmaCongrRight fun i => Equiv.addLeft (h i)) (Equiv.refl _)

/-- The ballot with labels h. -/
def shifted (pos : Names H f ≃ Fin m) (h : ∀ i, H i) : Ballot m := pos.permCongr (turn h)

omit [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
theorem shifted_slot (pos : Names H f ≃ Fin m) (h : ∀ i, H i) (s : Names H f) :
    shifted pos h (pos s) = pos (turn h s) := by simp [shifted]

omit [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
theorem shifted_name (pos : Names H f ≃ Fin m) (h : ∀ i, H i) (s : Names H f) :
    (shifted pos h).symm (pos s) = pos ((turn h).symm s) := by
  rw [Equiv.symm_apply_eq,shifted_slot,Equiv.apply_symm_apply]

omit [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
/-- Equal labels in a group give equal places to its names. -/
theorem place_same (pos : Names H f ≃ Fin m) {h h' : ∀ i, H i} (c : Fin m)
    (hc : ∀ i a, pos.symm c = .inl ⟨i,a⟩ → h i = h' i) :
    (shifted pos h).symm c = (shifted pos h').symm c := by
  obtain ⟨s,rfl⟩ := pos.surjective c
  rw [shifted_name,shifted_name]
  congr 1
  rcases s with ⟨i,a⟩ | g
  · have h1 := hc i a (by simp)
    simp [turn,h1]
  · rfl

/-- Electorates whose labels match in every set of at most d groups have the same tables. -/
theorem shifted_tables {J : Type} [Fintype J] (pos : Names H f ≃ Fin m) (h h' : J → ∀ i, H i)
    (hI : ∀ I : Finset (Fin k), I.card ≤ d → ∃ σ : Perm J, ∀ j, ∀ i ∈ I, h' (σ j) i = h j i) :
    ∀ κ ∈ tableStats m d, ∑ j, κ (shifted pos (h j)) = ∑ j, κ (shifted pos (h' j)) := by
  classical
  rintro _ ⟨S,u,hS,rfl⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : h = h' := by funext j i; exact i.elim0
    rw [this]
  let i₀ : Fin k := ⟨0,hk⟩
  let grp (c : Fin m) : Fin k := match pos.symm c with
    | .inl ⟨i,_⟩ => i
    | .inr _ => i₀
  obtain ⟨σ,hσ⟩ := hI (S.image grp) (card_image_le.trans hS.le)
  rw [← Equiv.sum_comp σ fun j => (if ∀ c ∈ S, (shifted pos (h' j)).symm c = u c then (1:ℤ) else 0)]
  refine sum_congr rfl fun j _ => ?_
  have h1 (c) (hc : c ∈ S) : (shifted pos (h j)).symm c = (shifted pos (h' (σ j))).symm c := by
    refine place_same pos c fun i a hia => (hσ j i ?_).symm
    refine mem_image.mpr ⟨c,hc,?_⟩
    simp only [grp,hia]
  exact if_congr (forall₂_congr fun c hc => by rw [h1 c hc]) rfl rfl

/-- The set of the first k names. -/
def heads (hk : k ≤ m) (G : Ballot m) : Finset (Fin m) := univ.image fun i : Fin k => G (i.castLE hk)

omit [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
theorem shifted_top {pos : Names H f ≃ Fin m} (hpos : ∀ i, (pos (.inl ⟨i,0⟩)).val = i.val)
    (hk : k ≤ m) (h : ∀ i, H i) (i : Fin k) :
    shifted pos h (i.castLE hk) = pos (.inl ⟨i,h i⟩) := by
  have h1 : i.castLE hk = pos (.inl ⟨i,0⟩) := Fin.ext (hpos i).symm
  rw [h1,shifted_slot]
  simp [turn]

omit [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
/-- The set of the first k names determines all labels. -/
theorem heads_injective {pos : Names H f ≃ Fin m} (hpos : ∀ i, (pos (.inl ⟨i,0⟩)).val = i.val)
    (hk : k ≤ m) {h h' : ∀ i, H i} (he : heads hk (shifted pos h) = heads hk (shifted pos h')) :
    h = h' := by
  funext i
  have h1 : pos (.inl ⟨i,h i⟩) ∈ heads hk (shifted pos h') := by
    rw [← he]
    exact mem_image.mpr ⟨i,mem_univ i,shifted_top hpos hk h i⟩
  obtain ⟨j,_,hj⟩ := mem_image.mp h1
  rw [shifted_top hpos hk] at hj
  have h2 := Sum.inl.inj (pos.injective hj)
  obtain ⟨rfl,h3⟩ := Sigma.mk.inj_iff.mp h2
  exact (eq_of_heq h3).symm

#print axioms JointRanks.Predict.shifted_tables
#print axioms JointRanks.Predict.heads_injective
end JointRanks.Predict
