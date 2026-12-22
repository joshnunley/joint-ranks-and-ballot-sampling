import PermCount

/-! The law of one ordering of the pool. With probability 1-p the first h
names come from A without the distinguished name a. With probability p the
name a is at a uniform place among the first h and its companions come from
outside A. The remaining names follow in uniform order. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv
variable {L K h : ℕ} {p : ℝ}

def top (L h : ℕ) : Finset (Fin L) := univ.filter fun i => i.val < h
def cut (h : ℕ) (S : Entries (Fin L)) : Entries (Fin L) := S.filter fun e => e.1.val < h
def deep (h : ℕ) (S : Entries (Fin L)) : Entries (Fin L) := S.filter fun e => ¬ e.1.val < h

def onlyIn (h : ℕ) (Y : Finset (Fin L)) : Finset (Perm (Fin L)) :=
  univ.filter fun G => ∀ i : Fin L, i.val < h → G i ∈ Y

def markedIn (h : ℕ) (A : Finset (Fin L)) (a : Fin L) : Finset (Perm (Fin L)) :=
  univ.filter fun G => ∃ i : Fin L, i.val < h ∧ G i = a ∧ ∀ j : Fin L, j.val < h → j ≠ i → G j ∉ A

def rowLaw (p : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (G : Perm (Fin L)) : ℝ :=
  (if G ∈ onlyIn h (A.erase a) then (1-p)/(onlyIn h (A.erase a)).card else 0) +
  if G ∈ markedIn h A a then p/(markedIn h A a).card else 0

theorem top_card (hh : h ≤ L) : (top L h).card = h := by
  rw [← card_map Fin.valEmbedding]
  conv_rhs => rw [← card_range h]
  congr 1
  ext i
  simp only [top,mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply,mem_range]
  exact ⟨fun ⟨r,hr,he⟩ => he ▸ hr,fun hi => ⟨⟨i,hi.trans_le hh⟩,hi,rfl⟩⟩

theorem cut_union (h : ℕ) (S : Entries (Fin L)) : cut h S ∪ deep h S = S :=
  filter_union_filter_not_eq _ _

theorem cut_disjoint (h : ℕ) (S : Entries (Fin L)) : Disjoint (cut h S) (deep h S) :=
  disjoint_filter_filter_not _ _ _

theorem onlyIn_free (h : ℕ) (Y : Finset (Fin L)) : NameFree (onlyIn h Y) Y := by
  intro G hG c hc d hd
  refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
  have := (mem_filter.mp hG).2 i hi
  rw [Perm.mul_apply,swap_apply_def]
  split
  · exact hd
  split
  · exact hc
  · exact this

theorem onlyIn_place (h : ℕ) (Y : Finset (Fin L)) : PlaceFree (onlyIn h Y) (univ \ top L h) := by
  intro G hG i hi j hj
  refine mem_filter.mpr ⟨mem_univ _,fun k hk => ?_⟩
  have hi : ¬ i.val < h := fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hj : ¬ j.val < h := fun e => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hf : swap i j k = k :=
    swap_apply_of_ne_of_ne (fun e => hi (e ▸ hk)) fun e => hj (e ▸ hk)
  rw [Perm.mul_apply,hf]
  exact (mem_filter.mp hG).2 k hk

theorem markedIn_free {A : Finset (Fin L)} {a : Fin L} (ha : a ∈ A) :
    NameFree (markedIn h A a) (univ \ A) := by
  intro G hG c hc d hd
  obtain ⟨i,hi,hia,hr⟩ := (mem_filter.mp hG).2
  have hc := (mem_sdiff.mp hc).2
  have hd := (mem_sdiff.mp hd).2
  refine mem_filter.mpr ⟨mem_univ _,i,hi,?_,fun j hj hji => ?_⟩
  · rw [Perm.mul_apply,hia]
    exact swap_apply_of_ne_of_ne (fun e => hc (e ▸ ha)) fun e => hd (e ▸ ha)
  · rw [Perm.mul_apply,swap_apply_def]
    split
    · exact hd
    split
    · exact hc
    · exact hr j hj hji

theorem markedIn_deep (A : Finset (Fin L)) (a : Fin L) :
    PlaceFree (markedIn h A a) (univ \ top L h) := by
  intro G hG i hi j hj
  obtain ⟨k,hk,hka,hr⟩ := (mem_filter.mp hG).2
  have hi : ¬ i.val < h := fun e => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hj : ¬ j.val < h := fun e => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  have hf (l : Fin L) (hl : l.val < h) : swap i j l = l :=
    swap_apply_of_ne_of_ne (fun e => hi (e ▸ hl)) fun e => hj (e ▸ hl)
  refine mem_filter.mpr ⟨mem_univ _,k,hk,by rw [Perm.mul_apply,hf k hk,hka],fun l hl hlk => ?_⟩
  rw [Perm.mul_apply,hf l hl]
  exact hr l hl hlk

theorem markedIn_top (A : Finset (Fin L)) (a : Fin L) :
    PlaceFree (markedIn h A a) (top L h) := by
  intro G hG i hi j hj
  obtain ⟨k,hk,hka,hr⟩ := (mem_filter.mp hG).2
  have hi := (mem_filter.mp hi).2
  have hj := (mem_filter.mp hj).2
  have hf (l : Fin L) (hl : l.val < h) : (swap i j l).val < h := by
    rw [swap_apply_def]
    split
    · exact hj
    split
    · exact hi
    · exact hl
  refine mem_filter.mpr ⟨mem_univ _,swap i j k,hf k hk,?_,fun l hl hlk => ?_⟩
  · rw [Perm.mul_apply,swap_apply_self,hka]
  · rw [Perm.mul_apply]
    refine hr _ (hf l hl) fun e => hlk ?_
    rw [← e,swap_apply_self]

theorem deep_count {F : Finset (Perm (Fin L))} (hh : h ≤ L)
    (hF : PlaceFree F (univ \ top L h)) {S : Entries (Fin L)} (hS : Consistent S) :
    (count F S : ℝ) ≤ count F (cut h S) / falling (L-h) (deep h S).card := by
  have hp : places (deep h S) ⊆ univ \ top L h := by
    intro i hi
    obtain ⟨c,hc⟩ := mem_places.mp hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_filter.mp hc).2 (mem_filter.mp e).2⟩
  have hq : (univ \ top L h) \ places (cut h S) = univ \ top L h := by
    refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun i hi hc => ?_)
    obtain ⟨c,hc⟩ := mem_places.mp hc
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩)
  have hcard : (univ \ top L h).card = L-h := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,top_card hh]
  have h1 := count_places hF (cut h S) (deep h S) (by rwa [cut_union]) (cut_disjoint h S) hp
  rw [hq,hcard,cut_union] at h1
  have hdS : Consistent (deep h S) := hS.subset (filter_subset _ _)
  have hle : (deep h S).card ≤ L-h := by
    rw [← hdS.places_card,← hcard]
    exact card_le_card hp
  rw [le_div_iff₀ (falling_pos hle),mul_comm]
  unfold falling
  exact_mod_cast h1

theorem ordinary_count (h : ℕ) (Y : Finset (Fin L)) {S : Entries (Fin L)}
    (hS : Consistent S) (hcut : ∀ e ∈ S, e.1.val < h) :
    (count (onlyIn h Y) S : ℝ) ≤
      if names S ⊆ Y then ((onlyIn h Y).card : ℝ) / falling Y.card (names S).card else 0 := by
  split
  · rename_i hY
    have h1 := count_names (onlyIn_free h Y) ∅ S (by rwa [empty_union]) (disjoint_empty_left _) hY
    simp only [names,image_empty,sdiff_empty,empty_union] at h1
    rw [hS.names_card,le_div_iff₀ (falling_pos (by
      rw [← hS.names_card]; exact card_le_card hY)),mul_comm]
    have h2 : count (onlyIn h Y) ∅ ≤ (onlyIn h Y).card := card_filter_le _ _
    unfold falling
    exact_mod_cast h1.trans h2
  · rename_i hY
    obtain ⟨c,hc,hcY⟩ := not_subset.mp hY
    obtain ⟨i,hi⟩ := mem_names.mp hc
    have : count (onlyIn h Y) S = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun G hG hm =>
      hcY (by
        have h1 := (mem_filter.mp hG).2 i (hcut _ hi)
        rwa [show G i = c from hm _ hi] at h1))
    rw [this,Nat.cast_zero]

theorem marked_count (hh : 0 < h) (hhL : h ≤ L) {A : Finset (Fin L)} {a : Fin L} (ha : a ∈ A)
    {S : Entries (Fin L)} (hS : Consistent S) (hcut : ∀ e ∈ S, e.1.val < h) :
    (count (markedIn h A a) S : ℝ) ≤ (markedIn h A a).card *
      ((if Disjoint (names S) A then 1/falling (L-A.card) (names S).card else 0) +
       if a ∈ names S ∧ Disjoint ((names S).erase a) A then
        1/(h:ℝ)/falling (L-A.card) ((names S).card-1) else 0) := by
  have hYc : (univ \ A).card = L - A.card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have h0 : count (markedIn h A a) ∅ ≤ (markedIn h A a).card := card_filter_le _ _
  by_cases haN : a ∈ names S
  · by_cases hd : Disjoint ((names S).erase a) A
    · have hd1 : ¬ Disjoint (names S) A := fun e => disjoint_left.mp e haN ha
      rw [if_neg hd1,if_pos ⟨haN,hd⟩,zero_add]
      obtain ⟨i,hi⟩ := mem_names.mp haN
      let E := S.erase (i,a)
      have hu : {(i,a)} ∪ E = S := by
        rw [← insert_eq]; exact insert_erase hi
      have hnE : names E ⊆ univ \ A := by
        intro c hc
        obtain ⟨j,hj⟩ := mem_names.mp hc
        have hj := mem_erase.mp hj
        refine mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd (mem_erase.mpr ⟨fun e => ?_,
          mem_names.mpr ⟨j,hj.2⟩⟩)⟩
        exact hj.1 (hS.2 (mem_coe.mpr hj.2) (mem_coe.mpr hi) e)
      have h1 := count_names (markedIn_free (h:=h) ha) {(i,a)} E (by rwa [hu])
        (disjoint_singleton_left.mpr (notMem_erase _ _)) hnE
      have hq : (univ \ A) \ names {(i,a)} = univ \ A := by
        refine sdiff_eq_self_of_disjoint (disjoint_left.mpr fun x hx hx' => ?_)
        have : x = a := by simpa [names] using hx'
        exact (mem_sdiff.mp hx).2 (this ▸ ha)
      rw [hq,hu,hYc] at h1
      have hEc : E.card = (names S).card - 1 := by rw [hS.names_card]; exact card_erase_of_mem hi
      rw [hEc] at h1
      have h2 := count_places (markedIn_top (h:=h) A a) ∅ {(i,a)}
        (by rw [empty_union]; exact hS.subset (singleton_subset_iff.mpr hi))
        (disjoint_empty_left _)
        (by
          intro x hx
          have : x = i := by simpa [places] using hx
          rw [this]; exact mem_filter.mpr ⟨mem_univ _,hcut _ hi⟩)
      simp only [places,image_empty,sdiff_empty,empty_union,card_singleton,
        Nat.descFactorial_one,top_card hhL] at h2
      have hle : (names S).card - 1 ≤ L - A.card := by
        rw [← hEc,← hYc,← (hS.subset (erase_subset _ _)).names_card]
        exact card_le_card hnE
      have hf := falling_pos hle
      rw [mul_div_assoc',mul_one_div,le_div_iff₀ hf,le_div_iff₀ hh']
      have h1' : falling (L-A.card) ((names S).card-1) * count (markedIn h A a) S ≤
          (count (markedIn h A a) {(i,a)} : ℝ) := by
        unfold falling; exact_mod_cast h1
      have h2' : (h:ℝ) * count (markedIn h A a) {(i,a)} ≤ (markedIn h A a).card := by
        exact_mod_cast h2.trans h0
      calc _ = (h:ℝ) * (falling (L-A.card) ((names S).card-1) * count (markedIn h A a) S) := by ring
        _ ≤ h * count (markedIn h A a) {(i,a)} := mul_le_mul_of_nonneg_left h1' hh'.le
        _ ≤ _ := h2'
    · obtain ⟨c,hc,hcA⟩ := not_disjoint_iff.mp hd
      obtain ⟨hca,hc⟩ := mem_erase.mp hc
      obtain ⟨j,hj⟩ := mem_names.mp hc
      have : count (markedIn h A a) S = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun G hG hm => by
          obtain ⟨i,hi,hia,hr⟩ := (mem_filter.mp hG).2
          have hjc : G j = c := hm _ hj
          exact hr j (hcut _ hj) (fun e => hca (by rw [← hjc,e,hia])) (hjc ▸ hcA))
      rw [this,Nat.cast_zero]
      refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_) <;> split <;>
        first | exact le_rfl | exact div_nonneg (by positivity) (falling_nonneg _ _)
  · by_cases hd : Disjoint (names S) A
    · rw [if_pos hd,if_neg fun e => haN e.1,add_zero]
      have hnE : names S ⊆ univ \ A := fun c hc =>
        mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp hd hc⟩
      have h1 := count_names (markedIn_free (h:=h) ha) ∅ S (by rwa [empty_union])
        (disjoint_empty_left _) hnE
      simp only [names,image_empty,sdiff_empty,empty_union] at h1
      rw [hYc] at h1
      have hle : S.card ≤ L - A.card := by
        rw [← hYc,← hS.names_card]; exact card_le_card hnE
      rw [hS.names_card,mul_one_div,le_div_iff₀ (falling_pos hle),mul_comm]
      unfold falling
      exact_mod_cast h1.trans h0
    · obtain ⟨c,hc,hcA⟩ := not_disjoint_iff.mp hd
      obtain ⟨j,hj⟩ := mem_names.mp hc
      have hca : c ≠ a := fun e => haN (e ▸ hc)
      have : count (markedIn h A a) S = 0 :=
        card_eq_zero.mpr (filter_eq_empty_iff.mpr fun G hG hm => by
          obtain ⟨i,hi,hia,hr⟩ := (mem_filter.mp hG).2
          have hjc : G j = c := hm _ hj
          exact hr j (hcut _ hj) (fun e => hca (by rw [← hjc,e,hia])) (hjc ▸ hcA))
      rw [this,Nat.cast_zero]
      refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_) <;> split <;>
        first | exact le_rfl | exact div_nonneg (by positivity) (falling_nonneg _ _)

theorem law_count (p : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (S : Entries (Fin L)) :
    (∑ G, rowLaw p h A a G * if matches_ S G then 1 else 0) =
      (1-p)/(onlyIn h (A.erase a)).card * count (onlyIn h (A.erase a)) S +
      p/(markedIn h A a).card * count (markedIn h A a) S := by
  have key (F : Finset (Perm (Fin L))) (c : ℝ) :
      (∑ G, (if G ∈ F then c else 0) * if matches_ S G then 1 else 0) = c * count F S := by
    have h1 (G : Perm (Fin L)) : (if G ∈ F then c else 0) * (if matches_ S G then 1 else 0) =
        if G ∈ F.filter (matches_ S) then c else 0 := by
      by_cases hG : G ∈ F <;> by_cases hm : matches_ S G <;> simp [hG,hm]
    simp only [h1]
    rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp only [rowLaw,add_mul,sum_add_distrib,key]

theorem rowLaw_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (h : ℕ) (A : Finset (Fin L)) (a : Fin L)
    (G : Perm (Fin L)) : 0 ≤ rowLaw p h A a G := by
  have : 0 ≤ 1-p := by linarith
  unfold rowLaw
  refine add_nonneg ?_ ?_ <;> split <;> positivity

/-- The chance of prescribed entries, in terms of the names in the first h places. -/
theorem row_bound (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 < h) (hhL : h ≤ L)
    {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L} (ha : a ∈ A) (S : Entries (Fin L)) :
    (∑ G, rowLaw p h A a G * if matches_ S G then 1 else 0) ≤
      seenRow p h K A a (names (cut h S)) / falling (L-h) (deep h S).card := by
  have hq : 0 ≤ 1-p := by linarith
  by_cases hS : Consistent S
  · have hSc : Consistent (cut h S) := hS.subset (filter_subset _ _)
    have hcut : ∀ e ∈ cut h S, e.1.val < h := fun e he => (mem_filter.mp he).2
    have hdS : Consistent (deep h S) := hS.subset (filter_subset _ _)
    have hle : (deep h S).card ≤ L-h := by
      rw [← hdS.places_card,
        show L - h = (univ \ top L h).card by
          rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,top_card hhL]]
      refine card_le_card fun i hi => ?_
      obtain ⟨c,hc⟩ := mem_places.mp hi
      exact mem_sdiff.mpr ⟨mem_univ _,fun e => (mem_filter.mp hc).2 (mem_filter.mp e).2⟩
    have hf := falling_pos hle
    rw [law_count,le_div_iff₀ hf]
    have h1 := deep_count hhL (onlyIn_place h (A.erase a)) hS
    have h2 := deep_count hhL (markedIn_deep (h:=h) A a) hS
    rw [le_div_iff₀ hf] at h1 h2
    have h3 := ordinary_count h (A.erase a) hSc hcut
    have h4 := marked_count hh hhL ha hSc hcut
    rw [card_erase_of_mem ha,hA] at h3
    rw [hA] at h4
    rw [add_mul,mul_assoc,mul_assoc]
    have h5 := h1.trans h3
    have h6 := h2.trans h4
    set N := names (cut h S)
    have hsub : N ⊆ A.erase a ↔ N ⊆ A ∧ a ∉ N := by
      rw [subset_erase]
    have e1 : (1-p)/(onlyIn h (A.erase a)).card *
        (count (onlyIn h (A.erase a)) S * falling (L-h) (deep h S).card) ≤
        if N ⊆ A ∧ a ∉ N then (1-p)/falling (K-1) N.card else 0 := by
      refine (mul_le_mul_of_nonneg_left h5 (div_nonneg hq (Nat.cast_nonneg _))).trans ?_
      simp only [hsub]
      split
      · by_cases h0 : ((onlyIn h (A.erase a)).card : ℝ) = 0
        · rw [h0,div_zero,zero_mul]; exact div_nonneg hq (falling_nonneg _ _)
        · exact le_of_eq (by field_simp)
      · simp
    have e2 : p/(markedIn h A a).card *
        (count (markedIn h A a) S * falling (L-h) (deep h S).card) ≤
        (if Disjoint N A then p/falling (Fintype.card (Fin L) - K) N.card else 0) +
        if a ∈ N ∧ Disjoint (N.erase a) A then
          p/h/falling (Fintype.card (Fin L) - K) (N.card-1) else 0 := by
      refine (mul_le_mul_of_nonneg_left h6 (div_nonneg hp (Nat.cast_nonneg _))).trans ?_
      rw [Fintype.card_fin]
      have hz : p/((markedIn h A a).card:ℝ) * (markedIn h A a).card ≤ p := by
        by_cases h0 : ((markedIn h A a).card : ℝ) = 0
        · rw [h0,div_zero,zero_mul]; exact hp
        · exact le_of_eq (by field_simp)
      rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_right hz (add_nonneg ?_ ?_)).trans_eq ?_
      · split
        · exact div_nonneg zero_le_one (falling_nonneg _ _)
        · exact le_rfl
      · split
        · exact div_nonneg (by positivity) (falling_nonneg _ _)
        · exact le_rfl
      · rw [mul_add]
        congr 1
        · split
          · ring
          · simp
        · split
          · ring
          · simp
    unfold seenRow
    rw [add_assoc]
    exact add_le_add e1 e2
  · rw [law_count,count_inconsistent _ hS,count_inconsistent _ hS]
    simp only [Nat.cast_zero,mul_zero,add_zero]
    exact div_nonneg (seenRow_nonneg hp hp1 (Nat.cast_nonneg h) _ _ _) (falling_nonneg _ _)

#print axioms JointRanks.Rare.row_bound
end JointRanks.Rare
