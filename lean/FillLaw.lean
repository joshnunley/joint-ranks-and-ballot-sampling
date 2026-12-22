import TreeStale

/-! Orders of the pool whose set of first h names has a prescribed weight. If the
weight is preserved when one more name is revealed, the weight of the names seen
is the chance of seeing them. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L h T : ℕ}

def fillLaw (h : ℕ) (w : Finset (Fin L) → ℝ) (G : Perm (Fin L)) : ℝ := w (lead h G) / tail L h

/-- A weight that does not increase when one more of the first h names is revealed. -/
structure Steady (h : ℕ) (w : Finset (Fin L) → ℝ) : Prop where
  nonneg : ∀ N, 0 ≤ w N
  step : ∀ N, N.card < h → ∑ c ∈ univ \ N, w (insert c N) ≤ w N

theorem fillLaw_nonneg (hh : h ≤ L) {w : Finset (Fin L) → ℝ} (hw : ∀ N, 0 ≤ w N)
    (G : Perm (Fin L)) : 0 ≤ fillLaw h w G := div_nonneg (hw _) (tail_pos hh).le

theorem consistent_insert {E : Entries (Fin L)} (hE : Consistent E) {i c : Fin L}
    (hi : i ∉ places E) (hc : c ∉ names E) : Consistent (insert (i,c) E) := by
  constructor
  · intro e he f hf hef
    rcases mem_insert.mp (mem_coe.mp he) with h1 | h1 <;>
      rcases mem_insert.mp (mem_coe.mp hf) with h2 | h2
    · rw [h1,h2]
    · refine absurd (mem_places.mpr ⟨f.2,?_⟩) hi
      rw [show i = f.1 by rw [← hef,h1]]; exact h2
    · refine absurd (mem_places.mpr ⟨e.2,?_⟩) hi
      rw [show i = e.1 by rw [hef,h2]]; exact h1
    · exact hE.1 (mem_coe.mpr h1) (mem_coe.mpr h2) hef
  · intro e he f hf hef
    rcases mem_insert.mp (mem_coe.mp he) with h1 | h1 <;>
      rcases mem_insert.mp (mem_coe.mp hf) with h2 | h2
    · rw [h1,h2]
    · refine absurd (mem_names.mpr ⟨f.1,?_⟩) hc
      rw [show c = f.2 by rw [← hef,h1]]; exact h2
    · refine absurd (mem_names.mpr ⟨e.1,?_⟩) hc
      rw [show c = e.2 by rw [hef,h2]]; exact h1
    · exact hE.2 (mem_coe.mpr h1) (mem_coe.mpr h2) hef

theorem places_top {E : Entries (Fin L)} : places (cut h E) ⊆ top L h := fun i hi => by
  obtain ⟨c,hc⟩ := mem_places.mp hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2⟩

theorem cut_room (hh : h ≤ L) {E : Entries (Fin L)} (hE : Consistent (cut h E)) {i : Fin L}
    (hi : i.val < h) (hiE : i ∉ places E) : (names (cut h E)).card < h := by
  rw [hE.names_card,← hE.places_card]
  conv_rhs => rw [← top_card (L:=L) hh]
  refine card_lt_card ((ssubset_iff_of_subset places_top).mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,
    fun h1 => hiE ?_⟩)
  obtain ⟨c,hc⟩ := mem_places.mp h1
  exact mem_places.mpr ⟨c,(mem_filter.mp hc).1⟩

/-- All of the first h names are known. -/
theorem full_prefix (hh : h ≤ L) {E : Entries (Fin L)} (hE : Consistent E)
    (hp : top L h ⊆ places E) (w : Finset (Fin L) → ℝ) :
    chance (fillLaw h w) E = w (names (cut h E)) / falling (L-h) (deep h E).card := by
  have hcE : Consistent (cut h E) := hE.subset (filter_subset _ _)
  have hl (G : Perm (Fin L)) (hG : matches_ E G) : lead h G = names (cut h E) := by
    ext c
    rw [mem_lead,mem_names]
    constructor
    · rintro ⟨i,hi,hc⟩
      obtain ⟨d,hd⟩ := mem_places.mp (hp (mem_filter.mpr ⟨mem_univ _,hi⟩))
      have : G i = d := hG _ hd
      exact ⟨i,mem_filter.mpr ⟨by rw [← hc,this]; exact hd,hi⟩⟩
    · rintro ⟨i,hi⟩
      obtain ⟨h1,h2⟩ := mem_filter.mp hi
      exact ⟨i,h2,hG _ h1⟩
  have h1 : chance (fillLaw h w) E = w (names (cut h E)) / tail L h * count univ E := by
    unfold chance count
    rw [card_eq_sum_ones,sum_filter,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun G _ => ?_
    by_cases hG : matches_ E G
    · rw [if_pos hG,if_pos hG,fillLaw,hl G hG,Nat.cast_one]
    · rw [if_neg hG,if_neg hG,Nat.cast_zero]
      ring
  have hc : (cut h E).card = h := by
    have h2 : places (cut h E) = top L h := subset_antisymm places_top fun i hi => by
      obtain ⟨d,hd⟩ := mem_places.mp (hp hi)
      exact mem_places.mpr ⟨d,mem_filter.mpr ⟨hd,(mem_filter.mp hi).2⟩⟩
    rw [← hcE.places_card,h2,top_card hh]
  have hs : (deep h E).card ≤ L-h := by
    have h2 := card_split h E
    have h3 : E.card ≤ L := by
      rw [← hE.places_card]
      exact (card_le_univ _).trans_eq (Fintype.card_fin L)
    omega
  have h2 := count_names_eq (F:=(univ : Finset (Perm (Fin L)))) (Y:=univ)
    (fun _ _ _ _ _ _ => mem_univ _) E hE (subset_univ _) fun _ _ _ _ => mem_univ _
  rw [card_univ,Fintype.card_fin,card_univ,← card_split h E,hc] at h2
  have h3 : L.descFactorial (h+(deep h E).card) =
      (L-h).descFactorial (deep h E).card * L.descFactorial h := by
    have := Nat.descFactorial_mul_descFactorial (n:=L) (Nat.le_add_right h (deep h E).card)
    rw [Nat.add_sub_cancel_left] at this
    exact this.symm
  rw [h3] at h2
  have h4 : falling (L-h) (deep h E).card * falling L h * (count univ E : ℝ) =
      (Fintype.card (Perm (Fin L)) : ℝ) := by unfold falling; exact_mod_cast h2
  have f1 := (falling_pos hs).ne'
  have f2 := (falling_pos hh).ne'
  have f3 : (Fintype.card (Perm (Fin L)) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [h1]
  unfold tail
  rw [← h4] at f3 ⊢
  have f4 : (count univ E : ℝ) ≠ 0 := right_ne_zero_of_mul f3
  field_simp

theorem names_insert {E : Entries (Fin L)} {i c : Fin L} :
    names (insert (i,c) E) = insert c (names E) := image_insert _ _ _

theorem places_insert {E : Entries (Fin L)} {i c : Fin L} :
    places (insert (i,c) E) = insert i (places E) := image_insert _ _ _

theorem fewer {E : Entries (Fin L)} {i c : Fin L} (hi : i ∈ top L h \ places E) {r : ℕ}
    (hr : (top L h \ places E).card = r+1) : (top L h \ places (insert (i,c) E)).card = r := by
  rw [places_insert,sdiff_insert,card_erase_of_mem hi,hr,Nat.add_sub_cancel]

theorem fill_bound (hh : h ≤ L) {w : Finset (Fin L) → ℝ} (hw : Steady h w) (r : ℕ) :
    ∀ E : Entries (Fin L), Consistent E → (top L h \ places E).card = r →
      chance (fillLaw h w) E ≤ w (names (cut h E)) / falling (L-h) (deep h E).card := by
  induction r with
  | zero =>
    intro E hE hr
    exact (full_prefix hh hE (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hr)) w).le
  | succ r ih =>
    intro E hE hr
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (top L h \ places E).card by omega)
    obtain ⟨hit,hiE⟩ := mem_sdiff.mp hi
    have hih := (mem_filter.mp hit).2
    rw [← chance_split _ E i]
    have h1 (c) : chance (fillLaw h w) (insert (i,c) E) ≤ if c ∈ univ \ names (cut h E) then
        w (insert c (names (cut h E))) / falling (L-h) (deep h E).card else 0 := by
      by_cases hc : c ∈ names E
      · rw [chance_inconsistent _ fun h2 => (insert_consistent h2 fun h3 =>
          hiE (mem_places.mpr ⟨c,h3⟩)).2 hc]
        split
        · exact div_nonneg (hw.nonneg _) (falling_nonneg _ _)
        · exact le_rfl
      · have hc' : c ∉ names (cut h E) := fun h2 => hc (image_subset_image (filter_subset _ _) h2)
        rw [if_pos (mem_sdiff.mpr ⟨mem_univ _,hc'⟩)]
        have h2 := ih _ (consistent_insert hE hiE hc) (fewer (c:=c) hi hr)
        rwa [cut_insert,deep_insert,if_pos hih,if_pos hih,names_insert] at h2
    refine (sum_le_sum fun c _ => h1 c).trans ?_
    rw [sum_ite_mem,univ_inter,← sum_div]
    exact div_le_div_of_nonneg_right (hw.step _ (cut_room hh (hE.subset (filter_subset _ _)) hih hiE))
      (falling_nonneg _ _)

theorem fill_exact (hh : h ≤ L) {w : Finset (Fin L) → ℝ}
    (hw : ∀ N, N.card < h → ∑ c ∈ univ \ N, w (insert c N) = w N) (r : ℕ) :
    ∀ E : Entries (Fin L), Consistent E → (∀ e ∈ E, e.1.val < h) →
      (top L h \ places E).card = r → chance (fillLaw h w) E = w (names E) := by
  have hcut (E : Entries (Fin L)) (h1 : ∀ e ∈ E, e.1.val < h) : cut h E = E := filter_true_of_mem h1
  induction r with
  | zero =>
    intro E hE h1 hr
    have h2 : deep h E = ∅ := filter_eq_empty_iff.mpr fun e he => not_not.mpr (h1 e he)
    rw [full_prefix hh hE (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hr)) w,hcut E h1,h2]
    simp [falling]
  | succ r ih =>
    intro E hE h1 hr
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (top L h \ places E).card by omega)
    obtain ⟨hit,hiE⟩ := mem_sdiff.mp hi
    have hih := (mem_filter.mp hit).2
    have hroom := cut_room hh (hE.subset (filter_subset _ _)) hih hiE
    rw [hcut E h1] at hroom
    rw [← chance_split _ E i,← hw _ hroom]
    refine ((sum_subset (subset_univ (univ \ names E)) fun c _ hc => ?_).symm).trans
      (sum_congr rfl fun c hc => ?_)
    · have hc : c ∈ names E := by simpa using hc
      exact chance_inconsistent _ fun h2 => (insert_consistent h2 fun h3 =>
        hiE (mem_places.mpr ⟨c,h3⟩)).2 hc
    · rw [ih _ (consistent_insert hE hiE (mem_sdiff.mp hc).2) (fun e he => ?_)
        (fewer (c:=c) hi hr),names_insert]
      rcases mem_insert.mp he with h2 | h2
      · rw [h2]; exact hih
      · exact h1 e h2

theorem fill_total (hh : h ≤ L) {w : Finset (Fin L) → ℝ}
    (hw : ∀ N, N.card < h → ∑ c ∈ univ \ N, w (insert c N) = w N) (h1 : w ∅ = 1) :
    ∑ G, fillLaw h w G = 1 := by
  have h2 := fill_exact hh hw _ ∅ ⟨by simp,by simp⟩ (by simp) rfl
  rw [show names (∅ : Entries (Fin L)) = ∅ from rfl,h1] at h2
  rw [← h2]
  unfold chance
  refine sum_congr rfl fun G _ => ?_
  have hm : matches_ ∅ G := fun e he => absurd he (notMem_empty e)
  rw [if_pos hm,mul_one]

/-- Each of the first h places has the same law. -/
theorem fill_one (hh : h ≤ L) {w : Finset (Fin L) → ℝ}
    (hw : ∀ N, N.card < h → ∑ c ∈ univ \ N, w (insert c N) = w N) {i : Fin L} (hi : i.val < h)
    (c : Fin L) : (∑ G, fillLaw h w G * if G i = c then 1 else 0) = w {c} := by
  have h2 := fill_exact hh hw _ {(i,c)} ⟨by simp,by simp⟩ (by simpa using hi) rfl
  rw [show names ({(i,c)} : Entries (Fin L)) = {c} by simp [names]] at h2
  rw [← h2]
  unfold chance
  exact sum_congr rfl fun G _ => by simp [matches_]

#print axioms JointRanks.Rare.fill_bound
#print axioms JointRanks.Rare.fill_total
#print axioms JointRanks.Rare.fill_one
end JointRanks.Rare
