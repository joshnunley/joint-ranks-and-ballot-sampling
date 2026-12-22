import HideFill
import RankingBound

/-! Ballots that hide a name. The first r positions hold one member of each of r
groups. Then come the first b names of an order of the pool, the other names in a fixed
order, and at the end everything else. Once the members of the groups are known, reading
a ballot means reading the order of the pool. -/
noncomputable section
namespace JointRanks.Hide
open Finset Equiv JointRanks.Reading JointRanks.Rare
open JointRanks.Rankings (Voter)
variable {r L o b m : ℕ} {k : Fin r → ℕ}

abbrev Cand (k : Fin r → ℕ) (L o : ℕ) := (Σ i, Fin (k i)) ⊕ (Fin L ⊕ Fin o)

/-- Place of a name when the pool is in its first order. Names at the end share a value. -/
def level (b : ℕ) (g : Voter k) : Cand k L o → ℕ
  | .inl a => if g a.1 = a.2 then a.1.val else r+b+1
  | .inr (.inl c) => if c.val < b then r+c.val else r+b+1
  | .inr (.inr _) => r+b

def turn (k : Fin r → ℕ) (o : ℕ) (G : Perm (Fin L)) : Cand k L o ≃ Cand k L o :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr G (Equiv.refl _))

variable (e : Cand k L o ≃ Fin m)

def base (b : ℕ) (g : Voter k) : Ballot m := Tuple.sort fun c => level b g (e.symm c)

def shown (b : ℕ) (x : Voter k × Perm (Fin L)) : Ballot m :=
  (base e b x.1).trans (e.symm.trans ((turn k o x.2).trans e))

def size (r b o j : ℕ) : ℕ := if j < r+b then j+1 else r+b+o

/-- One unit shared over the names whose place is at most j. -/
def share (b j : ℕ) (x : Voter k × Perm (Fin L)) (c : Cand k L o) : ℝ :=
  if level b x.1 ((turn k o x.2).symm c) ≤ j then 1/(size r b o j:ℝ) else 0

theorem share_nonneg (j : ℕ) (x : Voter k × Perm (Fin L)) (c : Cand k L o) :
    0 ≤ share b j x c := by unfold share; split <;> positivity

theorem fin_count {n l : ℕ} (h : l ≤ n) : (univ.filter fun i : Fin n => i.val < l).card = l :=
  top_card (L:=n) h

theorem level_count (hb : b ≤ L) {j : ℕ} (hj : j ≤ r+b) (g : Voter k) :
    ∑ c : Cand k L o, (if level b g c ≤ j then (1:ℝ) else 0) = size r b o j := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sigma]
  have h2 (i : Fin r) : ∑ c : Fin (k i), (if level (L:=L) (o:=o) b g (.inl ⟨i,c⟩) ≤ j then (1:ℝ)
      else 0) = if i.val < j+1 then 1 else 0 := by
    have h3 (c : Fin (k i)) : (if level (L:=L) (o:=o) b g (.inl ⟨i,c⟩) ≤ j then (1:ℝ) else 0) =
        if g i = c then (if i.val < j+1 then 1 else 0) else 0 := by
      unfold level
      by_cases h : g i = c
      · simp [h]
      · simp only [h,if_false]
        rw [if_neg (by omega)]
    simp only [h3]
    simp
  have h4 (c : Fin L) : (if level (k:=k) (o:=o) b g (.inr (.inl c)) ≤ j then (1:ℝ) else 0) =
      if c.val < min b (j+1-r) then 1 else 0 := by
    refine if_congr ?_ rfl rfl
    change (if c.val < b then r+c.val else r+b+1) ≤ j ↔ _
    split <;> omega
  have h5 (c : Fin o) : (if level (k:=k) (L:=L) b g (.inr (.inr c)) ≤ j then (1:ℝ) else 0) =
      if r+b ≤ j then 1 else 0 := rfl
  simp only [h2,h4,h5]
  rw [sum_boole,sum_boole,fin_count ((min_le_left _ _).trans hb)]
  have h6 : (univ.filter fun i : Fin r => i.val < j+1).card = min r (j+1) := by
    have : (univ.filter fun i : Fin r => i.val < j+1) =
        univ.filter fun i : Fin r => i.val < min r (j+1) := by
      ext i; simp only [mem_filter,mem_univ,true_and]; have := i.isLt; omega
    rw [this,fin_count (min_le_left _ _)]
  rw [h6]
  unfold size
  by_cases h : j < r+b
  · rw [if_pos h]
    simp only [if_neg (not_le.mpr h),sum_const_zero,add_zero]
    rw [← Nat.cast_add]
    congr 1
    omega
  · rw [if_neg h]
    simp only [if_pos (not_lt.mp h),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [← Nat.cast_add,← Nat.cast_add]
    congr 1
    omega

theorem share_agrees (hb : b ≤ L) (ho : 0 < o) {j : ℕ} (hj : j ≤ r+b)
    (x : Voter k × Perm (Fin L)) :
    agrees (shown e b x) fun c => share b j x (e.symm c) := by
  refine ⟨fun c => share_nonneg _ _ _,?_,fun p q hpq => ?_⟩
  · rw [Equiv.sum_comp e.symm fun c => share b j x c,← Equiv.sum_comp (turn k o x.2)]
    have h0 : (size r b o j:ℝ) ≠ 0 := by
      unfold size; split
      · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      · exact Nat.cast_ne_zero.mpr (by omega)
    have h1 (c : Cand k L o) : share b j x (turn k o x.2 c) =
        (if level b x.1 c ≤ j then (1:ℝ) else 0)/size r b o j := by
      unfold share
      rw [Equiv.symm_apply_apply]
      split <;> simp
    simp only [h1]
    rw [← sum_div,level_count hb hj,div_self h0]
  · have h := Tuple.monotone_sort (fun c => level b x.1 (e.symm c)) hpq
    simp only [Function.comp] at h
    have h1 (p : Fin m) : share b j x (e.symm (shown e b x p)) =
        if level b x.1 (e.symm (base e b x.1 p)) ≤ j then 1/(size r b o j:ℝ) else 0 := by
      unfold share shown
      simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
    dsimp only
    rw [h1,h1]
    split
    · rename_i h2
      have h3 : level b x.1 (e.symm (base e b x.1 p)) ≤ j := h.trans h2
      rw [if_pos h3]
    · split
      · positivity
      · exact le_rfl

/-- Position of the pool name with place i. -/
def slot (b : ℕ) (g : Voter k) (i : Fin L) : Fin m := (base e b g).symm (e (.inr (.inl i)))
def pool (c : Fin L) : Fin m := e (.inr (.inl c))

theorem slot_inj (g : Voter k) {i j : Fin L} (h : slot e b g i = slot e b g j) : i = j := by
  simpa [slot] using h

theorem pool_inj {c d : Fin L} (h : pool e c = pool e d) : c = d := by simpa [pool] using h

theorem shown_slot (x : Voter k × Perm (Fin L)) (i : Fin L) :
    shown e b x (slot e b x.1 i) = pool e (x.2 i) := by
  simp [shown,slot,pool,turn]

theorem shown_other (x : Voter k × Perm (Fin L)) {p : Fin m} (hp : ∀ i, p ≠ slot e b x.1 i) :
    shown e b x p = base e b x.1 p := by
  unfold shown
  simp only [Equiv.trans_apply]
  rcases h : e.symm (base e b x.1 p) with a | (c | t)
  · rw [Equiv.symm_apply_eq] at h
    rw [h]; rfl
  · exfalso
    refine hp c ?_
    rw [Equiv.symm_apply_eq] at h
    rw [slot,← h,Equiv.symm_apply_apply]
  · rw [Equiv.symm_apply_eq] at h
    rw [h]; rfl

/-- The entries that concern the pool. -/
def pull (b : ℕ) (g : Voter k) (E : Entries (Fin m)) : Entries (Fin L) :=
  univ.filter fun x => (slot e b g x.1,pool e x.2) ∈ E

/-- The other entries are those of the fixed part of the ballot. -/
def Fixed (b : ℕ) (g : Voter k) (E : Entries (Fin m)) : Prop :=
  ∀ x ∈ E, (∃ i c, x = (slot e b g i,pool e c)) ∨
    (∀ i, x.1 ≠ slot e b g i) ∧ base e b g x.1 = x.2

theorem shown_matches (x : Voter k × Perm (Fin L)) (E : Entries (Fin m)) :
    matches_ E (shown e b x) ↔ Fixed e b x.1 E ∧ matches_ (pull e b x.1 E) x.2 := by
  constructor
  · intro h
    refine ⟨fun y hy => ?_,fun y hy => ?_⟩
    · have h1 := h y hy
      by_cases h2 : ∃ i, y.1 = slot e b x.1 i
      · obtain ⟨i,hi⟩ := h2
        rw [hi,shown_slot] at h1
        exact .inl ⟨i,x.2 i,Prod.ext hi h1.symm⟩
      · push Not at h2
        exact .inr ⟨h2,by rw [← shown_other e x h2]; exact h1⟩
    · have h1 := h _ (mem_filter.mp hy).2
      dsimp only at h1
      rw [shown_slot] at h1
      exact pool_inj e h1
  · rintro ⟨h1,h2⟩ y hy
    rcases h1 y hy with ⟨i,c,rfl⟩ | ⟨h3,h4⟩
    · dsimp only
      rw [shown_slot]
      have : x.2 i = c := h2 (i,c) (mem_filter.mpr ⟨mem_univ _,hy⟩)
      rw [this]
    · rw [shown_other e x h3]; exact h4

theorem pull_empty (g : Voter k) : pull e b g ∅ = ∅ := by simp [pull]
theorem fixed_empty (g : Voter k) : Fixed e b g ∅ := fun x hx => absurd hx (notMem_empty x)

theorem pull_insert (g : Voter k) (E : Entries (Fin m)) (i c : Fin L) :
    pull e b g (insert (slot e b g i,pool e c) E) = insert (i,c) (pull e b g E) := by
  ext x
  simp only [pull,mem_filter,mem_univ,true_and,mem_insert]
  refine or_congr_left ?_
  constructor
  · intro h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact Prod.ext (slot_inj e g h1) (pool_inj e h2)
  · intro h; rw [h]

theorem pull_other (g : Voter k) (E : Entries (Fin m)) {p c : Fin m}
    (hp : ∀ i, p ≠ slot e b g i) : pull e b g (insert (p,c) E) = pull e b g E := by
  ext x
  simp only [pull,mem_filter,mem_univ,true_and,mem_insert]
  constructor
  · rintro (h | h)
    · exact absurd (Prod.mk.inj h).1.symm (hp _)
    · exact h
  · exact .inr

theorem fixed_insert (g : Voter k) (E : Entries (Fin m)) (y : Fin m × Fin m) :
    Fixed e b g (insert y E) ↔ Fixed e b g E ∧ ((∃ i c, y = (slot e b g i,pool e c)) ∨
      (∀ i, y.1 ≠ slot e b g i) ∧ base e b g y.1 = y.2) := by
  unfold Fixed
  rw [forall_mem_insert]
  exact and_comm

theorem pull_consistent (g : Voter k) {E : Entries (Fin m)} (h : Consistent E) :
    Consistent (pull e b g E) := by
  constructor
  · intro x hx y hy hxy
    have h1 := h.1 (mem_coe.mpr (mem_filter.mp (mem_coe.mp hx)).2)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hy)).2) (by dsimp only at hxy ⊢; rw [hxy])
    exact Prod.ext hxy (pool_inj e (Prod.mk.inj h1).2)
  · intro x hx y hy hxy
    have h1 := h.2 (mem_coe.mpr (mem_filter.mp (mem_coe.mp hx)).2)
      (mem_coe.mpr (mem_filter.mp (mem_coe.mp hy)).2) (by dsimp only at hxy ⊢; rw [hxy])
    exact Prod.ext (slot_inj e g (Prod.mk.inj h1).1) hxy

theorem pull_card (g : Voter k) (E : Entries (Fin m)) : (pull e b g E).card ≤ E.card := by
  refine card_le_card_of_injOn (fun x => (slot e b g x.1,pool e x.2)) (fun x hx => ?_) ?_
  · exact mem_coe.mpr (mem_filter.mp (mem_coe.mp hx)).2
  · intro x _ y _ h
    obtain ⟨h1,h2⟩ := Prod.mk.inj h
    exact Prod.ext (slot_inj e g h1) (pool_inj e h2)

open Classical in
/-- Average over the groups of a weight of the pool entries. -/
def blend (b : ℕ) (Φ : Entries (Fin L) → ℝ) (E : Entries (Fin m)) : ℝ :=
  ∑ g : Voter k, (1/(Fintype.card (Voter k):ℝ)) * if Fixed e b g E then Φ (pull e b g E) else 0

/-- Law of a ballot whose pool order follows ρ. -/
def spread (k : Fin r → ℕ) (ρ : Perm (Fin L) → ℝ) (x : Voter k × Perm (Fin L)) : ℝ :=
  1/(Fintype.card (Voter k):ℝ) * ρ x.2

theorem blend_nonneg {Φ : Entries (Fin L) → ℝ} (h : ∀ E, 0 ≤ Φ E) (E : Entries (Fin m)) :
    0 ≤ blend e b Φ E := sum_nonneg fun g _ => mul_nonneg (by positivity) (by
      split
      · exact h _
      · exact le_rfl)

theorem blend_empty (hk : ∀ i, 0 < k i) (Φ : Entries (Fin L) → ℝ) : blend e b Φ ∅ = Φ ∅ := by
  have : ∀ i, Nonempty (Fin (k i)) := fun i => ⟨⟨0,hk i⟩⟩
  have hn : (Fintype.card (Voter k):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold blend
  simp only [fixed_empty,if_true,pull_empty,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem blend_step {Φ : Entries (Fin L) → ℝ} (h0 : ∀ E, 0 ≤ Φ E)
    (h : ∀ E i, ∑ c, Φ (insert (i,c) E) ≤ Φ E) (E : Entries (Fin m)) (p : Fin m) :
    ∑ c, blend e b Φ (insert (p,c) E) ≤ blend e b Φ E := by
  classical
  unfold blend
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hE : Fixed e b g E
  swap
  · refine le_of_eq ((sum_eq_zero fun c _ => if_neg fun h1 => hE ?_).trans (if_neg hE).symm)
    exact ((fixed_insert e g E _).mp h1).1
  rw [if_pos hE]
  by_cases hp : ∃ i, p = slot e b g i
  · obtain ⟨i,rfl⟩ := hp
    refine le_trans ?_ (h (pull e b g E) i)
    have h1 : ∀ c : Fin m, (∀ d, c ≠ pool e d) →
        (if Fixed e b g (insert (slot e b g i,c) E) then
          Φ (pull e b g (insert (slot e b g i,c) E)) else 0) = 0 := fun c hc => by
      refine if_neg fun h2 => ?_
      rcases ((fixed_insert e g E _).mp h2).2 with ⟨j,d,h3⟩ | ⟨h3,_⟩
      · exact hc d (Prod.mk.inj h3).2
      · exact h3 i rfl
    have h2 : ∑ c : Fin m, (if Fixed e b g (insert (slot e b g i,c) E) then
          Φ (pull e b g (insert (slot e b g i,c) E)) else 0) =
        ∑ c ∈ univ.image (pool e), (if Fixed e b g (insert (slot e b g i,c) E) then
          Φ (pull e b g (insert (slot e b g i,c) E)) else 0) := by
      refine (sum_subset (subset_univ _) fun c _ hc => h1 c fun d hd => hc ?_).symm
      exact mem_image.mpr ⟨d,mem_univ _,hd.symm⟩
    rw [h2,sum_image fun c _ d _ hcd => pool_inj e hcd]
    refine sum_le_sum fun c _ => ?_
    rw [pull_insert]
    split
    · exact le_rfl
    · exact h0 _
  · push Not at hp
    rw [sum_eq_single (base e b g p)]
    · rw [pull_other e g E hp]
      split
      · exact le_rfl
      · exact h0 _
    · intro c _ hc
      refine if_neg fun h2 => ?_
      rcases ((fixed_insert e g E _).mp h2).2 with ⟨j,d,h3⟩ | ⟨_,h3⟩
      · exact hp j (Prod.mk.inj h3).1
      · exact hc h3.symm
    · simp

theorem hit_blend (ρ : Perm (Fin L) → ℝ) (E : Entries (Fin m)) :
    (∑ x, spread k ρ x * if matches_ E (shown e b x) then 1 else 0) = blend e b (chance ρ) E := by
  unfold blend chance spread
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun g _ => ?_
  by_cases h : Fixed e b g E
  · rw [if_pos h,mul_sum]
    refine sum_congr rfl fun G _ => ?_
    have := shown_matches (b:=b) e (g,G) E
    simp only [h,true_and] at this
    simp only [this]
    ring
  · rw [if_neg h,mul_zero]
    refine sum_eq_zero fun G _ => ?_
    have := shown_matches (b:=b) e (g,G) E
    simp only [h,false_and,iff_false] at this
    rw [if_neg this,mul_zero]

theorem blend_le {Φ Ψ : Entries (Fin L) → ℝ} {d : ℕ} {lam : ℝ}
    (h : ∀ E, Consistent E → E.card ≤ d → Φ E ≤ lam * Ψ E) {E : Entries (Fin m)}
    (hE : Consistent E) (hd : E.card ≤ d) : blend e b Φ E ≤ lam * blend e b Ψ E := by
  unfold blend
  rw [mul_sum]
  refine sum_le_sum fun g _ => ?_
  have h1 : (0:ℝ) ≤ 1/(Fintype.card (Voter k):ℝ) := by positivity
  split
  · have := mul_le_mul_of_nonneg_left (h _ (pull_consistent e g hE)
      ((pull_card (b:=b) e g E).trans hd)) h1
    linarith
  · simp

#print axioms JointRanks.Hide.share_agrees
#print axioms JointRanks.Hide.blend_step
#print axioms JointRanks.Hide.hit_blend
end JointRanks.Hide
