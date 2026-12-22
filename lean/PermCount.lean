import RareCompare
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm

/-! Counting orders of a finite pool with prescribed entries. An entry is a
pair of a position and a name. A family of orders that is preserved by
exchanging names in Y loses a factor |Y| minus the used names with every
prescribed name from Y, and similarly for positions. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv
variable {X : Type} [Fintype X] [DecidableEq X]

abbrev Entries (X : Type) := Finset (X × X)

def matches_ (S : Entries X) (G : Perm X) : Prop := ∀ e ∈ S, G e.1 = e.2

instance (S : Entries X) (G : Perm X) : Decidable (matches_ S G) :=
  inferInstanceAs (Decidable (∀ e ∈ S, G e.1 = e.2))

def count (F : Finset (Perm X)) (S : Entries X) : ℕ := (F.filter (matches_ S)).card

def names (S : Entries X) : Finset X := S.image Prod.snd
def places (S : Entries X) : Finset X := S.image Prod.fst

/-- The entries give each position one name and each name one position. -/
def Consistent (S : Entries X) : Prop :=
  Set.InjOn Prod.fst (S : Set (X × X)) ∧ Set.InjOn Prod.snd (S : Set (X × X))

omit [Fintype X] [DecidableEq X] in
theorem Consistent.subset {S S' : Entries X} (h : Consistent S) (hs : S' ⊆ S) : Consistent S' :=
  ⟨h.1.mono (coe_subset.mpr hs),h.2.mono (coe_subset.mpr hs)⟩

omit [Fintype X] in
theorem Consistent.names_card {S : Entries X} (h : Consistent S) : (names S).card = S.card :=
  card_image_of_injOn h.2

omit [Fintype X] in
theorem Consistent.places_card {S : Entries X} (h : Consistent S) : (places S).card = S.card :=
  card_image_of_injOn h.1

omit [Fintype X] [DecidableEq X] in
theorem matches_consistent {S : Entries X} {G : Perm X} (h : matches_ S G) : Consistent S := by
  constructor
  · intro e he f hf hef
    exact Prod.ext hef (by rw [← h e he,← h f hf,hef])
  · intro e he f hf hef
    exact Prod.ext (G.injective (by rw [h e he,h f hf,hef])) hef

theorem count_inconsistent (F : Finset (Perm X)) {S : Entries X} (h : ¬ Consistent S) :
    count F S = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun _ _ hG => h (matches_consistent hG))

omit [Fintype X] in
theorem matches_insert {S : Entries X} {G : Perm X} {i c : X} :
    matches_ (insert (i,c) S) G ↔ G i = c ∧ matches_ S G := by
  simp [matches_]

omit [Fintype X] in
theorem mem_names {S : Entries X} {c : X} : c ∈ names S ↔ ∃ i, (i,c) ∈ S := by simp [names]
omit [Fintype X] in
theorem mem_places {S : Entries X} {i : X} : i ∈ places S ↔ ∃ c, (i,c) ∈ S := by simp [places]

/-- Exchanging names in Y keeps orders in the family. -/
def NameFree (F : Finset (Perm X)) (Y : Finset X) : Prop :=
  ∀ G ∈ F, ∀ c ∈ Y, ∀ d ∈ Y, swap c d * G ∈ F

def PlaceFree (F : Finset (Perm X)) (Z : Finset X) : Prop :=
  ∀ G ∈ F, ∀ i ∈ Z, ∀ j ∈ Z, G * swap i j ∈ F

variable {F : Finset (Perm X)} {Y Z : Finset X} {S : Entries X} {i j c d : X}

theorem count_name_le (hF : NameFree F Y) (hc : c ∈ Y) (hd : d ∈ Y)
    (hc' : c ∉ names S) (hd' : d ∉ names S) :
    count F (insert (i,c) S) ≤ count F (insert (i,d) S) := by
  refine card_le_card_of_injOn (fun G => swap c d * G) ?_ fun G _ G' _ h => mul_left_cancel h
  intro G hG
  obtain ⟨hG,hm⟩ := mem_filter.mp (mem_coe.mp hG)
  obtain ⟨h1,h2⟩ := matches_insert.mp hm
  refine mem_coe.mpr (mem_filter.mpr ⟨hF G hG c hc d hd,matches_insert.mpr ⟨?_,fun e he => ?_⟩⟩)
  · simp [h1]
  · have h3 : e.2 ∈ names S := mem_image_of_mem _ he
    rw [Perm.mul_apply,h2 e he]
    exact swap_apply_of_ne_of_ne (fun h => hc' (by rw [← h]; exact h3))
      fun h => hd' (by rw [← h]; exact h3)

theorem count_place_le (hF : PlaceFree F Z) (hi : i ∈ Z) (hj : j ∈ Z)
    (hi' : i ∉ places S) (hj' : j ∉ places S) :
    count F (insert (i,c) S) ≤ count F (insert (j,c) S) := by
  refine card_le_card_of_injOn (fun G => G * swap i j) ?_ fun G _ G' _ h => mul_right_cancel h
  intro G hG
  obtain ⟨hG,hm⟩ := mem_filter.mp (mem_coe.mp hG)
  obtain ⟨h1,h2⟩ := matches_insert.mp hm
  refine mem_coe.mpr (mem_filter.mpr ⟨hF G hG i hi j hj,matches_insert.mpr ⟨?_,fun e he => ?_⟩⟩)
  · simp [h1]
  · have h3 : e.1 ∈ places S := mem_image_of_mem _ he
    rw [Perm.mul_apply,swap_apply_of_ne_of_ne (fun h => hi' (by rw [← h]; exact h3))
      fun h => hj' (by rw [← h]; exact h3)]
    exact h2 e he

theorem count_split_names (S : Entries X) (i : X) (D : Finset X) :
    ∑ c ∈ D, count F (insert (i,c) S) = ((F.filter (matches_ S)).filter fun G => G i ∈ D).card := by
  unfold count
  rw [card_eq_sum_card_fiberwise (f:=fun G : Perm X => G i) (t:=D)
    (fun G hG => mem_coe.mpr (mem_filter.mp (mem_coe.mp hG)).2)]
  refine sum_congr rfl fun c hc => congrArg _ ?_
  ext G
  simp only [mem_filter,matches_insert]
  exact ⟨fun h => ⟨⟨⟨h.1,h.2.2⟩,h.2.1 ▸ hc⟩,h.2.1⟩,fun h => ⟨h.1.1.1,h.2,h.1.1.2⟩⟩

theorem count_split_places (S : Entries X) (c : X) (D : Finset X) :
    ∑ i ∈ D, count F (insert (i,c) S) =
      ((F.filter (matches_ S)).filter fun G => G⁻¹ c ∈ D).card := by
  unfold count
  rw [card_eq_sum_card_fiberwise (f:=fun G : Perm X => G⁻¹ c) (t:=D)
    (fun G hG => mem_coe.mpr (mem_filter.mp (mem_coe.mp hG)).2)]
  refine sum_congr rfl fun i hi => congrArg _ ?_
  ext G
  have h (G : Perm X) : G i = c ↔ G⁻¹ c = i := by rw [Perm.inv_eq_iff_eq]; exact eq_comm
  simp only [mem_filter,matches_insert,h]
  exact ⟨fun h => ⟨⟨⟨h.1,h.2.2⟩,h.2.1 ▸ hi⟩,h.2.1⟩,fun h => ⟨h.1.1.1,h.2,h.1.1.2⟩⟩

theorem step_name (hF : NameFree F Y) (hc : c ∈ Y) (hc' : c ∉ names S) :
    (Y \ names S).card * count F (insert (i,c) S) ≤ count F S := by
  rw [← smul_eq_mul,← sum_const]
  calc ∑ _d ∈ Y \ names S, count F (insert (i,c) S) ≤
        ∑ d ∈ Y \ names S, count F (insert (i,d) S) := sum_le_sum fun d hd =>
          count_name_le hF hc (mem_sdiff.mp hd).1 hc' (mem_sdiff.mp hd).2
    _ = _ := count_split_names S i _
    _ ≤ _ := card_filter_le _ _

theorem step_place (hF : PlaceFree F Z) (hi : i ∈ Z) (hi' : i ∉ places S) :
    (Z \ places S).card * count F (insert (i,c) S) ≤ count F S := by
  rw [← smul_eq_mul,← sum_const]
  calc ∑ _d ∈ Z \ places S, count F (insert (i,c) S) ≤
        ∑ d ∈ Z \ places S, count F (insert (d,c) S) := sum_le_sum fun d hd =>
          count_place_le hF hi (mem_sdiff.mp hd).1 hi' (mem_sdiff.mp hd).2
    _ = _ := count_split_places S c _
    _ ≤ _ := card_filter_le _ _

/-- If the family always uses names of Y at position i the step is exact. -/
theorem step_name_eq (hF : NameFree F Y) (hc : c ∈ Y) (hc' : c ∉ names S)
    (hi : i ∉ places S) (hY : ∀ G ∈ F, G i ∈ Y) :
    (Y \ names S).card * count F (insert (i,c) S) = count F S := by
  rw [← smul_eq_mul,← sum_const]
  calc ∑ _d ∈ Y \ names S, count F (insert (i,c) S) =
        ∑ d ∈ Y \ names S, count F (insert (i,d) S) := sum_congr rfl fun d hd =>
          le_antisymm (count_name_le hF hc (mem_sdiff.mp hd).1 hc' (mem_sdiff.mp hd).2)
            (count_name_le hF (mem_sdiff.mp hd).1 hc (mem_sdiff.mp hd).2 hc')
    _ = _ := count_split_names S i _
    _ = _ := by
      unfold count
      congr 1
      refine filter_true_of_mem fun G hG => ?_
      obtain ⟨h1,h2⟩ := mem_filter.mp hG
      refine mem_sdiff.mpr ⟨hY G h1,fun h => ?_⟩
      obtain ⟨j,hj⟩ := mem_names.mp h
      have : j = i := G.injective (h2 _ hj)
      exact hi (mem_places.mpr ⟨_,this ▸ hj⟩)

omit [Fintype X] in
theorem names_union (S S' : Entries X) : names (S ∪ S') = names S ∪ names S' := image_union _ _
omit [Fintype X] in
theorem places_union (S S' : Entries X) : places (S ∪ S') = places S ∪ places S' := image_union _ _

/-- Prescribing a list of names from Y. -/
theorem count_names (hF : NameFree F Y) (S : Entries X) : ∀ E : Entries X,
    Consistent (S ∪ E) → Disjoint S E → names E ⊆ Y →
    (Y \ names S).card.descFactorial E.card * count F (S ∪ E) ≤ count F S := by
  intro E
  induction E using Finset.induction_on with
  | empty => intro _ _ _; simp
  | insert e E he ih =>
    intro hc hd hY
    have hsub : S ∪ E ⊆ S ∪ insert e E := union_subset_union_right (subset_insert _ _)
    have hu : S ∪ insert e E = insert (e.1,e.2) (S ∪ E) := by rw [union_insert]
    have heS : e ∉ S := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    have hd' : Disjoint S E := disjoint_of_subset_right (subset_insert _ _) hd
    have hY' : names E ⊆ Y := (image_subset_image (subset_insert _ _)).trans hY
    have hn : e.2 ∉ names (S ∪ E) := by
      intro h
      obtain ⟨i,hi⟩ := mem_names.mp h
      have := hc.2 (mem_coe.mpr (hsub hi)) (mem_coe.mpr (mem_union_right _ (mem_insert_self e E))) rfl
      rcases mem_union.mp hi with h | h
      · exact heS (this ▸ h)
      · exact he (this ▸ h)
    have h1 := step_name (F:=F) (i:=e.1) hF (hY (mem_image_of_mem _ (mem_insert_self e E))) hn
    have hcard : (Y \ names (S ∪ E)).card = (Y \ names S).card - E.card := by
      rw [names_union,← sup_eq_union,← sdiff_sdiff_left,card_sdiff_of_subset]
      · rw [(hc.subset (subset_union_right.trans hsub)).names_card]
      · intro x hx
        refine mem_sdiff.mpr ⟨hY' hx,fun h => ?_⟩
        obtain ⟨i,hi⟩ := mem_names.mp hx
        obtain ⟨j,hj⟩ := mem_names.mp h
        have := hc.2 (mem_coe.mpr (hsub (mem_union_right _ hi)))
          (mem_coe.mpr (hsub (mem_union_left _ hj))) rfl
        exact disjoint_left.mp hd' hj (this ▸ hi)
    rw [hu,card_insert_of_notMem he,Nat.descFactorial_succ]
    rw [hcard] at h1
    calc _ = (Y \ names S).card.descFactorial E.card *
          (((Y \ names S).card - E.card) * count F (insert (e.1,e.2) (S ∪ E))) := by ring
      _ ≤ (Y \ names S).card.descFactorial E.card * count F (S ∪ E) := Nat.mul_le_mul_left _ h1
      _ ≤ _ := ih (hc.subset hsub) hd' hY'

theorem count_places (hF : PlaceFree F Z) (S : Entries X) : ∀ E : Entries X,
    Consistent (S ∪ E) → Disjoint S E → places E ⊆ Z →
    (Z \ places S).card.descFactorial E.card * count F (S ∪ E) ≤ count F S := by
  intro E
  induction E using Finset.induction_on with
  | empty => intro _ _ _; simp
  | insert e E he ih =>
    intro hc hd hY
    have hsub : S ∪ E ⊆ S ∪ insert e E := union_subset_union_right (subset_insert _ _)
    have hu : S ∪ insert e E = insert (e.1,e.2) (S ∪ E) := by rw [union_insert]
    have heS : e ∉ S := fun h => disjoint_left.mp hd h (mem_insert_self _ _)
    have hd' : Disjoint S E := disjoint_of_subset_right (subset_insert _ _) hd
    have hY' : places E ⊆ Z := (image_subset_image (subset_insert _ _)).trans hY
    have hn : e.1 ∉ places (S ∪ E) := by
      intro h
      obtain ⟨i,hi⟩ := mem_places.mp h
      have := hc.1 (mem_coe.mpr (hsub hi)) (mem_coe.mpr (mem_union_right _ (mem_insert_self e E))) rfl
      rcases mem_union.mp hi with h | h
      · exact heS (this ▸ h)
      · exact he (this ▸ h)
    have h1 := step_place (F:=F) (c:=e.2) hF (hY (mem_image_of_mem _ (mem_insert_self e E))) hn
    have hcard : (Z \ places (S ∪ E)).card = (Z \ places S).card - E.card := by
      rw [places_union,← sup_eq_union,← sdiff_sdiff_left,card_sdiff_of_subset]
      · rw [(hc.subset (subset_union_right.trans hsub)).places_card]
      · intro x hx
        refine mem_sdiff.mpr ⟨hY' hx,fun h => ?_⟩
        obtain ⟨i,hi⟩ := mem_places.mp hx
        obtain ⟨j,hj⟩ := mem_places.mp h
        have := hc.1 (mem_coe.mpr (hsub (mem_union_right _ hi)))
          (mem_coe.mpr (hsub (mem_union_left _ hj))) rfl
        exact disjoint_left.mp hd' hj (this ▸ hi)
    rw [hu,card_insert_of_notMem he,Nat.descFactorial_succ]
    rw [hcard] at h1
    calc _ = (Z \ places S).card.descFactorial E.card *
          (((Z \ places S).card - E.card) * count F (insert (e.1,e.2) (S ∪ E))) := by ring
      _ ≤ (Z \ places S).card.descFactorial E.card * count F (S ∪ E) := Nat.mul_le_mul_left _ h1
      _ ≤ _ := ih (hc.subset hsub) hd' hY'

/-- The exact count when every position in the list always carries a name of Y. -/
theorem count_names_eq (hF : NameFree F Y) : ∀ E : Entries X,
    Consistent E → names E ⊆ Y → (∀ i ∈ places E, ∀ G ∈ F, G i ∈ Y) →
    Y.card.descFactorial E.card * count F E = F.card := by
  intro E
  induction E using Finset.induction_on with
  | empty =>
    intro _ _ _
    have : F.filter (matches_ ∅) = F := filter_true_of_mem fun _ _ e he => absurd he (notMem_empty e)
    simp [count,this]
  | insert e E he ih =>
    intro hc hY hG
    have hsub : E ⊆ insert e E := subset_insert _ _
    have hY' : names E ⊆ Y := (image_subset_image hsub).trans hY
    have hn : e.2 ∉ names E := by
      intro h
      obtain ⟨i,hi⟩ := mem_names.mp h
      have := hc.2 (mem_coe.mpr (hsub hi)) (mem_coe.mpr (mem_insert_self e E)) rfl
      exact he (this ▸ hi)
    have hp : e.1 ∉ places E := by
      intro h
      obtain ⟨i,hi⟩ := mem_places.mp h
      have := hc.1 (mem_coe.mpr (hsub hi)) (mem_coe.mpr (mem_insert_self e E)) rfl
      exact he (this ▸ hi)
    have h1 := step_name_eq (F:=F) hF (hY (mem_image_of_mem _ (mem_insert_self e E))) hn hp
      (hG _ (mem_image_of_mem _ (mem_insert_self e E)))
    have hcard : (Y \ names E).card = Y.card - E.card := by
      rw [card_sdiff_of_subset hY',(hc.subset hsub).names_card]
    rw [card_insert_of_notMem he,Nat.descFactorial_succ]
    rw [hcard] at h1
    calc _ = Y.card.descFactorial E.card *
          ((Y.card - E.card) * count F (insert (e.1,e.2) E)) := by ring
      _ = Y.card.descFactorial E.card * count F E := by rw [h1]
      _ = _ := ih (hc.subset hsub) hY' fun i hi => hG i (image_subset_image hsub hi)

#print axioms JointRanks.Rare.count_names
#print axioms JointRanks.Rare.count_places
#print axioms JointRanks.Rare.count_names_eq
end JointRanks.Rare
