import HideWeight

/-! Orders whose first h names have a given weight. If two weights agree on all sets
of at most d names, then the chances of any d entries agree, also for entries below
the first h places. The weight of the lists in which a stands alone is exact. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv
variable {L h d b : ℕ}

theorem chance_places (ρ : Perm (Fin L) → ℝ) (E : Entries (Fin L)) (c : Fin L) :
    ∑ i, chance ρ (insert (i,c) E) = chance ρ E := by
  unfold chance
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [← mul_sum]
  congr 1
  have h1 (i : Fin L) : G i = c ↔ i = G.symm c := (Equiv.eq_symm_apply _).symm
  simp only [matches_insert,h1]
  by_cases hm : matches_ E G <;> simp [hm]

theorem lead_swap {i j : Fin L} (hi : ¬ i.val < h) (hj : ¬ j.val < h) (G : Perm (Fin L)) :
    lead h (G * swap i j) = lead h G := by
  unfold lead
  refine image_congr fun k hk => ?_
  have hk : k.val < h := (mem_filter.mp (mem_coe.mp hk)).2
  have h1 : k ≠ i := fun e => hi (by rw [← e]; exact hk)
  have h2 : k ≠ j := fun e => hj (by rw [← e]; exact hk)
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne h1 h2]

/-- Places below the first h are exchangeable. -/
theorem deep_swap (w : Finset (Fin L) → ℝ) {E : Entries (Fin L)} {i j c : Fin L}
    (hi : ¬ i.val < h) (hj : ¬ j.val < h) (hiE : i ∉ places E) (hjE : j ∉ places E) :
    chance (fillLaw h w) (insert (i,c) E) = chance (fillLaw h w) (insert (j,c) E) := by
  unfold chance
  rw [← Equiv.sum_comp (Equiv.mulRight (swap i j))]
  refine sum_congr rfl fun G _ => ?_
  simp only [Equiv.coe_mulRight,fillLaw,lead_swap hi hj]
  congr 1
  refine if_congr ?_ rfl rfl
  rw [matches_insert,matches_insert,Perm.mul_apply,swap_apply_left]
  refine and_congr_right fun _ => forall₂_congr fun e he => ?_
  have h1 : e.1 ∈ places E := mem_image_of_mem _ he
  have h2 : e.1 ≠ i := fun h => hiE (by rw [← h]; exact h1)
  have h3 : e.1 ≠ j := fun h => hjE (by rw [← h]; exact h1)
  rw [Perm.mul_apply,swap_apply_of_ne_of_ne h2 h3]

theorem fill_same (hh : h ≤ L) {w w' : Finset (Fin L) → ℝ}
    (hw : ∀ N, N.card < h → ∑ c ∈ univ \ N, w (insert c N) = w N)
    (hw' : ∀ N, N.card < h → ∑ c ∈ univ \ N, w' (insert c N) = w' N)
    (he : ∀ N, N.card ≤ d → w N = w' N) (n : ℕ) :
    ∀ E : Entries (Fin L), Consistent E → E.card ≤ d → (deep h E).card = n →
      chance (fillLaw h w) E = chance (fillLaw h w') E := by
  induction n with
  | zero =>
    intro E hE hd hn
    have h1 : ∀ e ∈ E, e.1.val < h := fun e he => by
      by_contra hlt
      have : e ∈ deep h E := mem_filter.mpr ⟨he,hlt⟩
      rw [card_eq_zero.mp hn] at this
      exact notMem_empty _ this
    rw [fill_exact hh hw _ E hE h1 rfl,fill_exact hh hw' _ E hE h1 rfl]
    exact he _ (by rw [hE.names_card]; exact hd)
  | succ n ih =>
    intro E hE hd hn
    obtain ⟨⟨i,c⟩,hic⟩ := card_pos.mp (show 0 < (deep h E).card by omega)
    obtain ⟨hicE,hi⟩ := mem_filter.mp hic
    set E₀ := E.erase (i,c)
    have hins : insert (i,c) E₀ = E := insert_erase hicE
    have hcE : Consistent E₀ := hE.subset (erase_subset _ _)
    have hnew := insert_consistent (E:=E₀) (by rw [hins]; exact hE) (notMem_erase (i,c) E)
    have hdeep : (deep h E₀).card = n := by
      have : deep h E₀ = (deep h E).erase (i,c) := filter_erase _ _ _
      rw [this,card_erase_of_mem hic,hn,Nat.add_sub_cancel]
    have hcard : E₀.card + 1 = E.card := card_erase_add_one hicE
    let D := (univ \ places E₀).filter fun j : Fin L => ¬ j.val < h
    let U := (univ \ places E₀).filter fun j : Fin L => j.val < h
    have key (v : Finset (Fin L) → ℝ) : chance (fillLaw h v) E₀ =
        D.card * chance (fillLaw h v) E + ∑ j ∈ U, chance (fillLaw h v) (insert (j,c) E₀) := by
      rw [← chance_places _ E₀ c]
      have h1 : ∑ j ∈ univ \ places E₀, chance (fillLaw h v) (insert (j,c) E₀) =
          ∑ j, chance (fillLaw h v) (insert (j,c) E₀) := by
        refine sum_subset (subset_univ _) fun j _ hj => ?_
        have hj : j ∈ places E₀ := by simpa using hj
        refine chance_inconsistent _ fun hc => ?_
        have hnot : (j,c) ∉ E₀ := fun e => hnew.2 (mem_names.mpr ⟨j,e⟩)
        exact (insert_consistent hc hnot).1 hj
      rw [← h1,← sum_filter_not_add_sum_filter _ (fun j : Fin L => j.val < h)]
      congr 1
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨h2,h3⟩ := mem_filter.mp hj
      rw [deep_swap v h3 hi (mem_sdiff.mp h2).2 hnew.1,hins]
    have h1 := key w
    have h2 := key w'
    rw [ih E₀ hcE (by omega) hdeep] at h1
    have h3 : ∑ j ∈ U, chance (fillLaw h w) (insert (j,c) E₀) =
        ∑ j ∈ U, chance (fillLaw h w') (insert (j,c) E₀) := by
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨h4,h5⟩ := mem_filter.mp hj
      refine ih _ (consistent_insert hcE (mem_sdiff.mp h4).2 hnew.2) ?_ ?_
      · exact (card_insert_le _ _).trans (by omega)
      · rw [deep_insert,if_pos h5,hdeep]
    have hD : (D.card:ℝ) ≠ 0 := by
      refine Nat.cast_ne_zero.mpr (card_pos.mpr ⟨i,?_⟩).ne'
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hnew.1⟩,hi⟩
    refine mul_left_cancel₀ hD ?_
    linarith

variable {P α : ℕ → ℕ → ℝ} {A : Finset (Fin L)} {a c : Fin L}

/-- The distinguished name is in the block and no other member of the group is. -/
def Alone (b : ℕ) (A : Finset (Fin L)) (a : Fin L) (G : Perm (Fin L)) : Prop :=
  a ∈ lead b G ∧ lead b G ∩ A.erase a = ∅

instance (b : ℕ) (A : Finset (Fin L)) (a : Fin L) (G : Perm (Fin L)) :
    Decidable (Alone b A a G) := inferInstanceAs (Decidable (_ ∧ _))

theorem alone_law (hb : b ≤ L) (ha : a ∈ A) (G : Perm (Fin L)) :
    fillLaw b (favorW b P α A a) G * (if Alone b A a G then 1 else 0) =
      fillLaw b (aloneW b (α 0 (b-1)) A a) G := by
  have hc := lead_card hb G
  unfold fillLaw
  rw [div_mul_eq_mul_div]
  congr 1
  unfold aloneW
  by_cases h1 : lead b G ∩ A.erase a = ∅
  · by_cases h2 : a ∈ lead b G
    · have hA : Alone b A a G := ⟨h2,h1⟩
      rw [if_pos hA,if_pos h1,if_pos h2,mul_one]
      have h3 := parts_card A (lead b G)
      have h4 := erase_part ha h2
      rw [h1,card_empty] at h4
      have h5 : (lead b G ∩ Aᶜ).card = b-1 := by omega
      unfold favorW
      rw [if_pos hc.le,if_pos h2,h1,h5]
      simp [falling]
    · have hA : ¬ Alone b A a G := fun e => h2 e.1
      rw [if_neg hA,if_pos h1,if_neg h2,hc,Nat.sub_self]
      simp
  · have hA : ¬ Alone b A a G := fun e => h1 e.2
    rw [if_neg hA,if_neg h1,mul_zero]

/-- The chance that a stands alone at a given place. -/
theorem alone_place (hb : b ≤ L) (hB : b ≤ Aᶜ.card) (ha : a ∈ A) (q : ℝ) {i : Fin L}
    (hi : i.val < b) :
    (∑ G, fillLaw b (aloneW b q A a) G * if G i = a then 1 else 0) = q := by
  rw [fill_one hb (fun N hN => alone_step q ha hB hN) hi a]
  unfold aloneW
  have h1 : ({a} : Finset (Fin L)) ∩ A.erase a = ∅ := by
    rw [singleton_inter_of_notMem (notMem_erase _ _)]
  have h2 : ({a} : Finset (Fin L)) ∩ Aᶜ = ∅ := singleton_inter_of_notMem (by simpa using ha)
  rw [if_pos h1,if_pos (mem_singleton_self _),h2]
  simp [falling]

/-- The chance that a stands alone at a given place and c stands at another. -/
theorem alone_pair (hb : b ≤ L) (hB : b ≤ Aᶜ.card) (ha : a ∈ A) (hc : c ∈ Aᶜ) (q : ℝ)
    {i j : Fin L} (hi : i.val < b) (hj : j.val < b) (hij : i ≠ j) :
    (∑ G, fillLaw b (aloneW b q A a) G * if G i = a ∧ G j = c then 1 else 0) = q/Aᶜ.card := by
  have hac : a ≠ c := fun e => mem_compl.mp hc (e ▸ ha)
  have h1 := fill_exact hb (fun N hN => alone_step q ha hB hN) _ {(i,a),(j,c)}
    ⟨by simp [Set.InjOn,hij,hij.symm],by simp [Set.InjOn,hac,hac.symm]⟩ (by simp [hi,hj]) rfl
  have h2 : names ({(i,a),(j,c)} : Entries (Fin L)) = {a,c} := by simp [names]
  rw [h2] at h1
  have h3 : aloneW b q A a {a,c} = q/Aᶜ.card := by
    unfold aloneW
    have h4 : ({a,c} : Finset (Fin L)) ∩ A.erase a = ∅ := by
      ext x
      simp only [mem_inter,mem_insert,mem_singleton,mem_erase,notMem_empty,iff_false]
      rintro ⟨e | e,h5,h6⟩
      · exact h5 e
      · exact mem_compl.mp hc (e ▸ h6)
    have h5 : ({a,c} : Finset (Fin L)) ∩ Aᶜ = {c} := by
      ext x
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨e | e,h5⟩
        · exact absurd (e ▸ h5) (by simpa using ha)
        · exact e
      · intro e; exact ⟨.inr e,e ▸ hc⟩
    rw [if_pos h4,if_pos (by simp),h5,card_singleton]
    simp [falling]
  rw [← h3,← h1]
  unfold chance
  exact sum_congr rfl fun G _ => by simp [matches_]

#print axioms JointRanks.Rare.fill_same
#print axioms JointRanks.Rare.alone_law
#print axioms JointRanks.Rare.alone_pair
end JointRanks.Rare
