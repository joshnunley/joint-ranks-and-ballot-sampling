import DiluteCompare

/-! The averaged weight of lists with few hidden names and few repeated
companions is at most a constant times the reference weight. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h T : ℕ} {p ρ : ℝ}

/-- Companions of a on list j that occur on another list. -/
def repeats (M : Fin T → Finset (Fin L)) (a : Fin L) (j : Fin T) : Finset (Fin L) :=
  (M j).filter fun c => c ≠ a ∧ ∃ i, i ≠ j ∧ c ∈ M i

/-- Companions of a on list j that occur on no other list. -/
def singles (M : Fin T → Finset (Fin L)) (a : Fin L) (j : Fin T) : Finset (Fin L) :=
  (M j).filter fun c => c ≠ a ∧ ∀ i, i ≠ j → c ∉ M i

variable {M : Fin T → Finset (Fin L)} {a : Fin L} {j : Fin T}

theorem companions : (M j).erase a = singles M a j ∪ repeats M a j := by
  ext c
  simp only [singles,repeats,mem_erase,mem_union,mem_filter]
  constructor
  · rintro ⟨h1,h2⟩
    by_cases h : ∃ i, i ≠ j ∧ c ∈ M i
    · exact .inr ⟨h2,h1,h⟩
    · push Not at h; exact .inl ⟨h2,h1,h⟩
  · rintro (h | h) <;> exact ⟨h.2.1,h.1⟩

theorem companions_card (ha : a ∈ M j) :
    (M j).card - 1 = (singles M a j).card + (repeats M a j).card := by
  rw [← card_erase_of_mem ha,companions,card_union_of_disjoint]
  refine disjoint_left.mpr fun c h1 h2 => ?_
  obtain ⟨_,_,i,hi,hc⟩ := mem_filter.mp h2
  exact (mem_filter.mp h1).2.2 i hi hc

theorem singles_disjoint {i : Fin T} (hij : i ≠ j) : Disjoint (singles M a i) (singles M a j) :=
  disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2.2 j hij.symm (mem_filter.mp h2).1

/-- The lists that show a, and the others. -/
def shown (M : Fin T → Finset (Fin L)) (a : Fin L) : Finset (Fin T) := univ.filter fun j => a ∈ M j
def unshown (M : Fin T → Finset (Fin L)) (a : Fin L) : Finset (Fin T) := univ.filter fun j => a ∉ M j

def newNames (M : Fin T → Finset (Fin L)) (a : Fin L) : Finset (Fin L) :=
  (shown M a).biUnion (singles M a)
def oldNames (M : Fin T → Finset (Fin L)) (a : Fin L) : Finset (Fin L) :=
  (shown M a).biUnion (repeats M a)
def used (M : Fin T → Finset (Fin L)) (a : Fin L) : Finset (Fin L) :=
  insert a ((unshown M a).biUnion M ∪ oldNames M a)

theorem shown_split (M : Fin T → Finset (Fin L)) (a : Fin L) (f : Fin T → ℝ) :
    ∏ j, f j = (∏ j ∈ shown M a, f j) * ∏ j ∈ unshown M a, f j :=
  (prod_filter_mul_prod_filter_not univ (fun j => a ∈ M j) f).symm

theorem mem_shown : j ∈ shown M a ↔ a ∈ M j := by simp [shown]
theorem mem_unshown : j ∈ unshown M a ↔ a ∉ M j := by simp [unshown]

theorem new_disjoint (M : Fin T → Finset (Fin L)) (a : Fin L) :
    Disjoint (newNames M a) (used M a) := by
  rw [disjoint_left]
  intro c hc hQ
  obtain ⟨j,hj,hc⟩ := mem_biUnion.mp hc
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hc
  rcases mem_insert.mp hQ with e | e
  · exact h2 e
  rcases mem_union.mp e with e | e
  · obtain ⟨i,hi,hci⟩ := mem_biUnion.mp e
    exact h3 i (fun e => mem_unshown.mp hi (e ▸ mem_shown.mp hj)) hci
  · obtain ⟨i,hi,hci⟩ := mem_biUnion.mp e
    obtain ⟨g1,g2,k,g3,g4⟩ := mem_filter.mp hci
    by_cases hij : i = j
    · subst hij; exact h3 k g3 g4
    · exact h3 i hij g1

theorem unshown_used (hj : j ∈ unshown M a) : M j ⊆ used M a := fun _c hc =>
  mem_insert_of_mem (mem_union_left _ (mem_biUnion.mpr ⟨j,hj,hc⟩))

theorem old_used : oldNames M a ⊆ used M a := fun _ hc =>
  mem_insert_of_mem (mem_union_right _ hc)

theorem new_card : (newNames M a).card = ∑ j ∈ shown M a, (singles M a j).card :=
  card_biUnion fun _ _ _ _ hij => singles_disjoint hij

def Core (M : Fin T → Finset (Fin L)) (a : Fin L) (x : ℕ) (A : Finset (Fin L)) : Prop :=
  a ∈ A ∧ Disjoint (oldNames M a) A ∧ ∑ j ∈ unshown M a, (M j ∩ A).card ≤ x

open Classical in
/-- Reference weight of the lists without a, for sets A that can occur. -/
def core (p ρ : ℝ) (M : Fin T → Finset (Fin L)) (a : Fin L) (x : ℕ) (A : Finset (Fin L)) : ℝ :=
  if Core M a x A then ∏ j ∈ unshown M a, evenW p ρ A (M j) else 0

theorem even_nonneg (hs : Dilute L K h p ρ) (A N : Finset (Fin L)) : 0 ≤ evenW p ρ A N :=
  (even_steady hs A).nonneg N

theorem core_nonneg (hs : Dilute L K h p ρ) (x : ℕ) (A : Finset (Fin L)) :
    0 ≤ core p ρ M a x A := by
  unfold core; split
  · exact prod_nonneg fun j _ => even_nonneg hs A _
  · exact le_rfl

theorem core_blind (M : Fin T → Finset (Fin L)) (a : Fin L) (x : ℕ) :
    Blind (used M a) (core p ρ M a x) := by
  intro A c hc z hz hzQ hcA
  have h1 : a ∈ insert c (A.erase z) ↔ a ∈ A := by
    have hac : a ≠ c := fun e => hc (e ▸ mem_insert_self _ _)
    have haz : a ≠ z := fun e => hzQ (e ▸ mem_insert_self _ _)
    simp [hac,haz]
  have h2 : Disjoint (oldNames M a) (insert c (A.erase z)) ↔ Disjoint (oldNames M a) A := by
    rw [disjoint_iff_inter_eq_empty,disjoint_iff_inter_eq_empty,blind_inter old_used hc hzQ]
  have h3 : ∑ j ∈ unshown M a, (M j ∩ insert c (A.erase z)).card =
      ∑ j ∈ unshown M a, (M j ∩ A).card :=
    sum_congr rfl fun j hj => by rw [blind_inter (unshown_used hj) hc hzQ]
  have h4 : Core M a x (insert c (A.erase z)) ↔ Core M a x A := by
    unfold Core; rw [h1,h2,h3]
  unfold core
  by_cases h : Core M a x A
  · rw [if_pos h,if_pos (h4.mpr h)]
    exact prod_congr rfl fun j hj => even_blind (unshown_used hj) A c hc z hz hzQ hcA
  · rw [if_neg h,if_neg fun e => h (h4.mp e)]

theorem core_room {x : ℕ} {A : Finset (Fin L)} (hA : A.card = K) (hgA : core p ρ M a x A ≠ 0) :
    K-(x+1) ≤ (A \ used M a).card := by
  have h1 : Core M a x A := by
    by_contra e; exact hgA (if_neg e)
  have h2 : (used M a ∩ A).card ≤ x+1 := by
    have h3 : used M a ∩ A ⊆ insert a ((unshown M a).biUnion fun j => M j ∩ A) := by
      intro c hc
      obtain ⟨hcQ,hcA⟩ := mem_inter.mp hc
      rcases mem_insert.mp hcQ with e | e
      · exact mem_insert.mpr (.inl e)
      rcases mem_union.mp e with e | e
      · obtain ⟨j,hj,hcj⟩ := mem_biUnion.mp e
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,mem_inter.mpr ⟨hcj,hcA⟩⟩)
      · exact absurd hcA (disjoint_left.mp h1.2.1 e)
    refine (card_le_card h3).trans ((card_insert_le _ _).trans ?_)
    exact Nat.succ_le_succ (card_biUnion_le.trans h1.2.2)
  have h4 : (A \ used M a).card = A.card-(used M a ∩ A).card := card_sdiff
  omega

def fallAll (n : ℕ) (M : Fin T → Finset (Fin L)) (a : Fin L) : ℝ :=
  ∏ j ∈ shown M a, falling n ((M j).card-1)

theorem veil_left (hs : Dilute L K h p ρ) {x : ℕ} (hx : x+1 ≤ K) (M : Fin T → Finset (Fin L))
    (a : Fin L) (hF : 0 < fallAll (L-K) M a) :
    ∑ A ∈ powersetCard K univ with a ∈ A,
      (if ∑ j, (M j ∩ A).card ≤ x then ∏ j, veilW p ρ h A a (M j) else 0) ≤
        (1-(x:ℝ)/K)⁻¹ * ((p/h)^(shown M a).card / fallAll (L-K) M a *
          ∑ A ∈ powersetCard K univ with Disjoint (newNames M a) A, core p ρ M a x A) := by
  classical
  have hs1 := hs.small
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hp0 := hs.p0
  have hxK : (x:ℝ)/K < 1 := by rw [div_lt_one hK]; exact_mod_cast (by omega : x < K)
  have hω : 0 < (1-(x:ℝ)/K)⁻¹ := inv_pos.mpr (by linarith)
  rw [mul_sum,mul_sum,sum_filter,sum_filter]
  refine sum_le_sum fun A hA => ?_
  have hA := (mem_powersetCard.mp hA).2
  have hpos : 0 ≤ (1-(x:ℝ)/K)⁻¹ * ((p/h)^(shown M a).card / fallAll (L-K) M a *
      core p ρ M a x A) := mul_nonneg hω.le (mul_nonneg (by positivity) (core_nonneg hs x A))
  by_cases haA : a ∈ A
  swap
  · rw [if_neg haA]; split
    · exact hpos
    · exact le_rfl
  rw [if_pos haA]
  by_cases hxA : ∑ j, (M j ∩ A).card ≤ x
  swap
  · rw [if_neg hxA]; split
    · exact hpos
    · exact le_rfl
  rw [if_pos hxA]
  by_cases hd1 : ∀ j ∈ shown M a, Disjoint ((M j).erase a) A
  swap
  · push Not at hd1
    obtain ⟨j,hj,hd1⟩ := hd1
    rw [prod_eq_zero (mem_univ j) (by rw [veil_seen haA (mem_shown.mp hj),if_neg hd1,mul_zero])]
    split
    · exact hpos
    · exact le_rfl
  have hdC : Disjoint (newNames M a) A := disjoint_left.mpr fun c hc hcA => by
    obtain ⟨j,hj,hc⟩ := mem_biUnion.mp hc
    exact disjoint_left.mp (hd1 j hj) (by rw [companions]; exact mem_union_left _ hc) hcA
  have hdR : Disjoint (oldNames M a) A := disjoint_left.mpr fun c hc hcA => by
    obtain ⟨j,hj,hc⟩ := mem_biUnion.mp hc
    exact disjoint_left.mp (hd1 j hj) (by rw [companions]; exact mem_union_right _ hc) hcA
  have hxW : ∑ j ∈ unshown M a, (M j ∩ A).card ≤ x :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans hxA
  rw [if_pos hdC,shown_split M a]
  have h1 : ∏ j ∈ shown M a, veilW p ρ h A a (M j) =
      (p/h)^(shown M a).card / fallAll (L-K) M a := by
    unfold fallAll
    rw [← prod_const,← prod_div_distrib]
    refine prod_congr rfl fun j hj => ?_
    rw [veil_seen haA (mem_shown.mp hj),if_pos (hd1 j hj),hA,mul_one_div]
  have h2 : core p ρ M a x A = ∏ j ∈ unshown M a, evenW p ρ A (M j) := if_pos ⟨haA,hdR,hxW⟩
  have h3 : ∏ j ∈ unshown M a, veilW p ρ h A a (M j) ≤
      (1-(x:ℝ)/K)⁻¹ * ∏ j ∈ unshown M a, evenW p ρ A (M j) := by
    have h4 (j) (hj : j ∈ unshown M a) : (M j ∩ A).card ≤ x :=
      (single_le_sum (f:=fun j => (M j ∩ A).card) (fun _ _ => Nat.zero_le _) hj).trans hxW
    have h5 : ∑ j ∈ unshown M a, ((M j ∩ A).card:ℝ)/K ≤ x/K := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hxW) hK.le
    calc _ ≤ ∏ j ∈ unshown M a, ((1-((M j ∩ A).card:ℝ)/K)⁻¹ * evenW p ρ A (M j)) :=
          prod_le_prod (fun j _ => (veil_steady hs haA).nonneg _) fun j hj =>
            veil_row hs hA haA (mem_unshown.mp hj) (by have := h4 j hj; omega)
      _ = (∏ j ∈ unshown M a, (1-((M j ∩ A).card:ℝ)/K)⁻¹) * ∏ j ∈ unshown M a, evenW p ρ A (M j) :=
          prod_mul_distrib
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => even_nonneg hs A _)
          refine (inverse_prod (unshown M a) _ (fun j _ => by positivity) (h5.trans_lt hxK)).trans ?_
          exact inv_anti₀ (by linarith) (by linarith)
  rw [h1,h2]
  calc _ ≤ (p/h)^(shown M a).card / fallAll (L-K) M a *
          ((1-(x:ℝ)/K)⁻¹ * ∏ j ∈ unshown M a, evenW p ρ A (M j)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- Reference weight of the lists with a when e new companions belong to A. -/
def partW (p ρ : ℝ) (K n d : ℕ) (M : Fin T → Finset (Fin L)) (a : Fin L) (e : ℕ) : ℝ :=
  ((1-p)*(ρ/K))^(shown M a).card * (ρ*((n:ℝ)-d)/K)^e *
    (1-ρ)^((newNames M a).card-e+∑ j ∈ shown M a, (repeats M a j).card) / fallAll n M a

theorem even_term (hs : Dilute L K h p ρ) {d x : ℕ} (hd : d ≤ L-K) (hM : ∀ j, (M j).card ≤ d)
    {A : Finset (Fin L)} (hA : A.card = K) :
    partW p ρ K (L-K) d M a (A ∩ newNames M a).card * core p ρ M a x A ≤
      if a ∈ A then ∏ j, evenW p ρ A (M j) else 0 := by
  classical
  have hq : 0 ≤ 1-p := by linarith [hs.p1]
  have hr : 0 ≤ 1-ρ := by linarith [hs.r1]
  have hr0 := hs.r0
  have hnd : 0 ≤ ((L-K:ℕ):ℝ)-d := by
    have : (d:ℝ) ≤ ((L-K:ℕ):ℝ) := by exact_mod_cast hd
    linarith
  by_cases hc : Core M a x A
  swap
  · rw [show core p ρ M a x A = 0 from if_neg hc,mul_zero]
    split
    · exact prod_nonneg fun j _ => even_nonneg hs A _
    · exact le_rfl
  rw [show core p ρ M a x A = _ from if_pos hc,if_pos hc.1,shown_split M a]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => even_nonneg hs A _)
  have e1 (j) (hj : j ∈ shown M a) : (M j ∩ A).card = (A ∩ singles M a j).card+1 := by
    have h1 : M j ∩ A = insert a (A ∩ singles M a j) := by
      ext c
      simp only [mem_inter,mem_insert]
      constructor
      · rintro ⟨h1,h2⟩
        by_cases hca : c = a
        · exact .inl hca
        · have h3 : c ∈ (M j).erase a := mem_erase.mpr ⟨hca,h1⟩
          rw [companions] at h3
          rcases mem_union.mp h3 with h3 | h3
          · exact .inr ⟨h2,h3⟩
          · exact absurd h2 (disjoint_left.mp hc.2.1 (mem_biUnion.mpr ⟨j,hj,h3⟩))
      · rintro (h1 | h1)
        · rw [h1]; exact ⟨mem_shown.mp hj,hc.1⟩
        · exact ⟨(mem_filter.mp h1.2).1,h1.1⟩
    rw [h1,card_insert_of_notMem fun e => (mem_filter.mp (mem_inter.mp e).2).2.1 rfl]
  have e2 : (A ∩ newNames M a).card = ∑ j ∈ shown M a, (A ∩ singles M a j).card := by
    unfold newNames
    rw [inter_biUnion]
    exact card_biUnion fun j _ i _ hij => disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right (singles_disjoint hij))
  have e3 : (newNames M a).card-(A ∩ newNames M a).card+∑ j ∈ shown M a, (repeats M a j).card =
      ∑ j ∈ shown M a, ((M j).card-1-(A ∩ singles M a j).card) := by
    have h1 : ∑ j ∈ shown M a, ((M j).card-1-(A ∩ singles M a j).card) + (A ∩ newNames M a).card =
        (newNames M a).card + ∑ j ∈ shown M a, (repeats M a j).card := by
      rw [e2,new_card,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have h2 := companions_card (mem_shown.mp hj)
      have h3 : (A ∩ singles M a j).card ≤ (singles M a j).card := card_le_card inter_subset_right
      omega
    have h2 : (A ∩ newNames M a).card ≤ (newNames M a).card := card_le_card inter_subset_right
    omega
  have e4 : partW p ρ K (L-K) d M a (A ∩ newNames M a).card = ∏ j ∈ shown M a, ((1-p)*(ρ/K) *
      (ρ*(((L-K:ℕ):ℝ)-d)/K)^(A ∩ singles M a j).card *
      (1-ρ)^((M j).card-1-(A ∩ singles M a j).card) / falling (L-K) ((M j).card-1)) := by
    unfold partW fallAll
    rw [e3,prod_div_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,prod_pow_eq_pow_sum,
      prod_pow_eq_pow_sum,← e2]
  rw [e4]
  refine prod_le_prod (fun j _ => ?_) fun j hj =>
    even_low hs hA hd ((hM j).trans (Nat.le_succ d)) (e1 j hj)
  exact div_nonneg (by positivity) (falling_nonneg _ _)

/-- Moving D into the hidden set. -/
theorem even_part (hs : Dilute L K h p ρ) {d x y y' : ℕ} {θ : ℝ} (hd : d ≤ L-K)
    (hy0 : y ≤ K-(x+1)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : θ*(K*((L-K:ℕ):ℝ)) ≤ (((L-K:ℕ):ℝ)-d)*(((K-(x+1):ℕ):ℝ)-y))
    (hF : 0 < fallAll (L-K) M a) (hyy : y' ≤ y) {D : Finset (Fin L)} (hD : D ⊆ newNames M a)
    (hDy : D.card ≤ y') :
    (((1-p)*(ρ/K))^(shown M a).card * (1-ρ)^(∑ j ∈ shown M a, (repeats M a j).card) /
        fallAll (L-K) M a *
        ∑ A ∈ powersetCard K univ with Disjoint (newNames M a) A, core p ρ M a x A) *
      (θ^y' * (ρ^D.card*(1-ρ)^((newNames M a).card-D.card))) ≤
    partW p ρ K (L-K) d M a D.card *
      ∑ A ∈ powersetCard K univ with A ∩ newNames M a = D, core p ρ M a x A := by
  have hs1 := hs.small
  have hs2 := hs.pos
  have hs3 := hs.room
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hq : 0 ≤ 1-p := by linarith [hs.p1]
  have hr : 0 ≤ 1-ρ := by linarith [hs.r1]
  have hr0 := hs.r0
  have h1 := swap_part (K:=K) (k:=K-(x+1)) hD (core_nonneg (M:=M) (a:=a) hs x) (core_blind M a x)
    (new_disjoint M a) fun A hA hne => core_room hA hne
  rw [Fintype.card_fin] at h1
  set n := L-K
  set Z := ∑ A ∈ powersetCard K univ with Disjoint (newNames M a) A, core p ρ M a x A
  have hZ0 : 0 ≤ Z := sum_nonneg fun A _ => core_nonneg hs x A
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnd : 0 ≤ (n:ℝ)-d := by
    have : (d:ℝ) ≤ n := by exact_mod_cast hd
    linarith
  have hk0 : 0 ≤ ((K-(x+1):ℕ):ℝ)-y := by
    have : (y:ℝ) ≤ ((K-(x+1):ℕ):ℝ) := by exact_mod_cast hy0
    linarith
  have h2 : (((K-(x+1):ℕ):ℝ)-y)^D.card ≤ ((K-(x+1)).descFactorial D.card : ℝ) := by
    have h3 := Nat.pow_sub_le_descFactorial (K-(x+1)) D.card
    have h4 : ((K-(x+1):ℕ):ℝ)-y ≤ ((K-(x+1)+1-D.card:ℕ):ℝ) := by
      rw [Nat.cast_sub (show D.card ≤ K-(x+1)+1 by omega)]
      have : (D.card:ℝ) ≤ y := by exact_mod_cast hDy.trans hyy
      push_cast; linarith
    exact (pow_le_pow_left₀ hk0 h4 _).trans (by exact_mod_cast h3)
  have h5 : (n.descFactorial D.card : ℝ) ≤ (n:ℝ)^D.card := by
    exact_mod_cast Nat.descFactorial_le_pow n D.card
  set G := ∑ A ∈ powersetCard K univ with A ∩ newNames M a = D, core p ρ M a x A
  have hG : 0 ≤ G := sum_nonneg fun A _ => core_nonneg hs x A
  have h6 : (((K-(x+1):ℕ):ℝ)-y)^D.card * Z ≤ (n:ℝ)^D.card * G :=
    (mul_le_mul_of_nonneg_right h2 hZ0).trans (h1.trans (mul_le_mul_of_nonneg_right h5 hG))
  set k' := ((K-(x+1):ℕ):ℝ)-y
  have h7 : θ^y' * ρ^D.card * Z ≤ (ρ*((n:ℝ)-d)/K)^D.card * G := by
    have h8 : θ^y' ≤ θ^D.card := pow_le_pow_of_le_one hθ0 hθ1 hDy
    have h9 : (θ*(K*n))^D.card ≤ (((n:ℝ)-d)*k')^D.card := pow_le_pow_left₀ (by positivity) hθ _
    have h10 : 0 < (K:ℝ)^D.card*(n:ℝ)^D.card := by positivity
    refine le_of_mul_le_mul_left ?_ h10
    calc (K:ℝ)^D.card*(n:ℝ)^D.card * (θ^y' * ρ^D.card * Z) ≤
          (K:ℝ)^D.card*(n:ℝ)^D.card * (θ^D.card * ρ^D.card * Z) := by gcongr
      _ = ρ^D.card * ((θ*(K*n))^D.card * Z) := by rw [mul_pow,mul_pow]; ring
      _ ≤ ρ^D.card * ((((n:ℝ)-d)*k')^D.card * Z) := by gcongr
      _ = ρ^D.card * ((n:ℝ)-d)^D.card * (k'^D.card * Z) := by rw [mul_pow]; ring
      _ ≤ ρ^D.card * ((n:ℝ)-d)^D.card * ((n:ℝ)^D.card * G) := by gcongr
      _ = _ := by rw [div_pow,mul_pow]; field_simp
  unfold partW
  rw [pow_add]
  set r := ∑ j ∈ shown M a, (repeats M a j).card
  set v := (shown M a).card
  set F := fallAll n M a
  calc _ = ((1-p)*(ρ/K))^v * (1-ρ)^r / F * (1-ρ)^((newNames M a).card-D.card) *
          (θ^y' * ρ^D.card * Z) := by ring
    _ ≤ ((1-p)*(ρ/K))^v * (1-ρ)^r / F * (1-ρ)^((newNames M a).card-D.card) *
        ((ρ*((n:ℝ)-d)/K)^D.card * G) := by gcongr
    _ = _ := by ring

theorem even_right (hs : Dilute L K h p ρ) {d x y y' : ℕ} {θ : ℝ} (hd : d ≤ L-K)
    (hy0 : y ≤ K-(x+1)) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hθ : θ*(K*((L-K:ℕ):ℝ)) ≤ (((L-K:ℕ):ℝ)-d)*(((K-(x+1):ℕ):ℝ)-y))
    (hF : 0 < fallAll (L-K) M a) (hyy : y' ≤ y) (hM : ∀ j, (M j).card ≤ d)
    (hy' : 2*((newNames M a).card*ρ) ≤ y'+1) :
    (((1-p)*(ρ/K))^(shown M a).card * (1-ρ)^(∑ j ∈ shown M a, (repeats M a j).card) /
        fallAll (L-K) M a *
        ∑ A ∈ powersetCard K univ with Disjoint (newNames M a) A, core p ρ M a x A) *
      (θ^y' * (1/2)) ≤
    ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, evenW p ρ A (M j) := by
  classical
  have hq : 0 ≤ 1-p := by linarith [hs.p1]
  have hr : 0 ≤ 1-ρ := by linarith [hs.r1]
  have hr0 := hs.r0
  have hZ0 : 0 ≤ ∑ A ∈ powersetCard K univ with Disjoint (newNames M a) A, core p ρ M a x A :=
    sum_nonneg fun A _ => core_nonneg hs x A
  have hnd : 0 ≤ ((L-K:ℕ):ℝ)-d := by
    have : (d:ℝ) ≤ ((L-K:ℕ):ℝ) := by exact_mod_cast hd
    linarith
  have h1 := subset_half (newNames M a) hr0 hs.r1 hy'
  have hpart (D : Finset (Fin L)) (hD : D ⊆ newNames M a) (hDy : D.card ≤ y') :=
    even_part (M:=M) (a:=a) hs hd hy0 hθ0 hθ1 hθ hF hyy hD hDy
  have hP (e) : 0 ≤ partW p ρ K (L-K) d M a e := by unfold partW; positivity
  set base := ((1-p)*(ρ/K))^(shown M a).card * (1-ρ)^(∑ j ∈ shown M a, (repeats M a j).card) /
    fallAll (L-K) M a * ∑ A ∈ powersetCard K univ with Disjoint (newNames M a) A, core p ρ M a x A
  have hbase : 0 ≤ base := by unfold base; positivity
  set C := newNames M a
  calc _ ≤ base * (θ^y' * ∑ D ∈ C.powerset with D.card ≤ y', ρ^D.card*(1-ρ)^(C.card-D.card)) := by
        gcongr
    _ = ∑ D ∈ C.powerset with D.card ≤ y',
          base * (θ^y' * (ρ^D.card*(1-ρ)^(C.card-D.card))) := by rw [mul_sum,mul_sum]
    _ ≤ ∑ D ∈ C.powerset with D.card ≤ y',
          partW p ρ K (L-K) d M a D.card *
            ∑ A ∈ powersetCard K univ with A ∩ C = D, core p ρ M a x A := by
        refine sum_le_sum fun D hD => ?_
        obtain ⟨h2,h3⟩ := mem_filter.mp hD
        exact hpart D (mem_powerset.mp h2) h3
    _ ≤ ∑ D ∈ C.powerset, partW p ρ K (L-K) d M a D.card *
          ∑ A ∈ powersetCard K univ with A ∩ C = D, core p ρ M a x A :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun D _ _ =>
          mul_nonneg (hP _) (sum_nonneg fun A _ => core_nonneg hs x A)
    _ ≤ ∑ D ∈ C.powerset, ∑ A ∈ powersetCard K univ with A ∩ C = D,
          if a ∈ A then ∏ j, evenW p ρ A (M j) else 0 := by
        refine sum_le_sum fun D _ => ?_
        rw [mul_sum]
        refine sum_le_sum fun A hA => ?_
        obtain ⟨h2,h3⟩ := mem_filter.mp hA
        rw [← h3]
        exact even_term hs hd hM (mem_powersetCard.mp h2).2
    _ = ∑ A ∈ powersetCard K univ, if a ∈ A then ∏ j, evenW p ρ A (M j) else 0 :=
        sum_fiberwise_of_maps_to (fun A _ => mem_powerset.mpr inter_subset_right) _
    _ = _ := (sum_filter _ _).symm

/-- The conditions on the sizes under which the two experiments compare. -/
structure Thin (L K h T d x : ℕ) (p ρ : ℝ) : Prop where
  law : Dilute L K h p ρ
  reads : d ≤ L-K
  group : x+1 ≤ K
  half : ρ ≤ 1/2
  marks : 4*p*K ≤ h*((1-p)*ρ)
  room : ∃ (θ : ℝ) (Y y : ℕ), y ≤ K-(x+1) ∧ 0 ≤ θ ∧ θ ≤ 1 ∧
    θ*(K*((L-K:ℕ):ℝ)) ≤ (((L-K:ℕ):ℝ)-d)*(((K-(x+1):ℕ):ℝ)-y) ∧ 1/2 ≤ θ^Y ∧
    2*(d*ρ) ≤ Y ∧ 2*((T*d:ℕ)*ρ) ≤ y

theorem veil_compare {d x : ℕ} (ht : Thin L K h T d x p ρ) (M : Fin T → Finset (Fin L))
    (hM : ∀ j, (M j).card ≤ d) (a : Fin L) (hrep : ∀ j, a ∈ M j → (repeats M a j).card ≤ 1) :
    ∑ A ∈ powersetCard K univ with a ∈ A,
        (if ∑ j, (M j ∩ A).card ≤ x then ∏ j, veilW p ρ h A a (M j) else 0) ≤
      2*(1-(x:ℝ)/K)⁻¹ * ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, evenW p ρ A (M j) := by
  have hs := ht.law
  have hx := ht.group
  have hd := ht.reads
  have hρ := ht.half
  have hbal := ht.marks
  obtain ⟨θ,Y,y,hy0,hθ0,hθ1,hθ,hθY,hY,hy⟩ := ht.room
  have hs1 := hs.small
  have hs2 := hs.pos
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hh : (0:ℝ) < h := Nat.cast_pos.mpr hs2
  have hq : 0 ≤ 1-p := by linarith [hs.p1]
  have hr : 0 ≤ 1-ρ := by linarith
  have hr0 := hs.r0
  have hp0 := hs.p0
  have hxK : (x:ℝ)/K < 1 := by rw [div_lt_one hK]; exact_mod_cast (by omega : x < K)
  have hω : 0 < (1-(x:ℝ)/K)⁻¹ := inv_pos.mpr (by linarith)
  have hF : 0 < fallAll (L-K) M a :=
    prod_pos fun j _ => falling_pos (by have := hM j; omega)
  have hrv : ∑ j ∈ shown M a, (repeats M a j).card ≤ (shown M a).card := by
    refine (sum_le_sum fun j hj => hrep j (mem_shown.mp hj)).trans_eq ?_
    rw [sum_const,smul_eq_mul,mul_one]
  have hCd : (newNames M a).card ≤ (shown M a).card*d := by
    rw [new_card]
    refine (sum_le_sum fun j hj => ?_).trans_eq (by rw [sum_const,smul_eq_mul])
    have := companions_card (mem_shown.mp hj)
    have := hM j
    omega
  have hvT : (shown M a).card ≤ T := (card_filter_le _ _).trans_eq (by rw [card_univ,Fintype.card_fin])
  set y' := ⌊2*((newNames M a).card*ρ)⌋₊ with hy'e
  have hy' : (y':ℝ) ≤ 2*((newNames M a).card*ρ) := Nat.floor_le (by positivity)
  have hyy : y' ≤ y := by
    have h1 : ((newNames M a).card:ℝ) ≤ (T*d:ℕ) := by
      exact_mod_cast hCd.trans (Nat.mul_le_mul_right d hvT)
    have : (y':ℝ) ≤ y := hy'.trans (le_trans (by gcongr) hy)
    exact_mod_cast this
  have hyv : y' ≤ Y*(shown M a).card := by
    have h1 : ((newNames M a).card:ℝ) ≤ (shown M a).card*d := by exact_mod_cast hCd
    have h2 := mul_le_mul_of_nonneg_right h1 hr0
    have h3 := mul_le_mul_of_nonneg_left hY (Nat.cast_nonneg (α:=ℝ) (shown M a).card)
    have : (y':ℝ) ≤ (Y*(shown M a).card:ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hleft := veil_left hs hx M a hF
  have hright := even_right (M:=M) (a:=a) hs hd hy0 hθ0 hθ1 hθ hF hyy hM (Nat.lt_floor_add_one _).le
  set Z := ∑ A ∈ powersetCard K univ with Disjoint (newNames M a) A, core p ρ M a x A
  have hZ0 : 0 ≤ Z := sum_nonneg fun A _ => core_nonneg hs x A
  set v := (shown M a).card
  set r := ∑ j ∈ shown M a, (repeats M a j).card
  set F := fallAll (L-K) M a
  have hcmp : (p/h)^v / F * Z ≤ 2*((((1-p)*(ρ/K))^v * (1-ρ)^r / F * Z) * (θ^y' * (1/2))) := by
    have h1 : (1/2:ℝ)^v ≤ (1-ρ)^r := by
      calc (1/2:ℝ)^v ≤ (1/2)^r := pow_le_pow_of_le_one (by norm_num) (by norm_num) hrv
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have h2 : (1/2:ℝ)^v ≤ θ^y' := by
      calc (1/2:ℝ)^v ≤ (θ^Y)^v := pow_le_pow_left₀ (by norm_num) hθY _
        _ = θ^(Y*v) := (pow_mul _ _ _).symm
        _ ≤ _ := pow_le_pow_of_le_one hθ0 hθ1 hyv
    have h3 : p/h ≤ (1-p)*(ρ/K)*(1/2)*(1/2) := by
      rw [div_le_iff₀ hh]
      have h4 : p*(4*K) ≤ (1-p)*ρ*h := by linarith
      rw [show (1-p)*(ρ/K)*(1/2)*(1/2)*h = ((1-p)*ρ*h)/(4*K) by field_simp; ring,
        le_div_iff₀ (by positivity)]
      exact h4
    have h4 : (p/h)^v ≤ ((1-p)*(ρ/K))^v * (1-ρ)^r * θ^y' := by
      calc (p/h)^v ≤ ((1-p)*(ρ/K)*(1/2)*(1/2))^v := pow_le_pow_left₀ (by positivity) h3 _
        _ = ((1-p)*(ρ/K))^v * (1/2)^v * (1/2)^v := by rw [mul_pow,mul_pow]
        _ ≤ _ := by gcongr
    calc (p/h)^v / F * Z ≤ (((1-p)*(ρ/K))^v * (1-ρ)^r * θ^y') / F * Z := by gcongr
      _ = _ := by ring
  calc _ ≤ _ := hleft
    _ ≤ _ := mul_le_mul_of_nonneg_left hcmp hω.le
    _ ≤ (1-(x:ℝ)/K)⁻¹ * (2*∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, evenW p ρ A (M j)) := by
        gcongr
    _ = _ := by ring

#print axioms JointRanks.Rare.veil_compare
end JointRanks.Rare
