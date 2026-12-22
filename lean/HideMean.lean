import HideBallot
import ShiftTree

/-! Rivals and their utilities on ballots that hide a name. A rival from a group earns
its share when it is chosen, and a rival from the pool earns its share when it stands
alone in the block. In all other cases the unit is spread over a long prefix. -/
noncomputable section
namespace JointRanks.Hide
open Finset Equiv JointRanks.Reading JointRanks.Rare
open JointRanks.Rankings (Voter)
variable {r L o b m d T : ℕ} {k : Fin r → ℕ} {P α : ℕ → ℕ → ℝ} {A : Finset (Fin L)}

abbrev Rival (k : Fin r → ℕ) (A : Finset (Fin L)) := (Σ i, Fin (k i)) ⊕ {a // a ∈ A}

def weightOf (b : ℕ) (P α : ℕ → ℕ → ℝ) (A : Finset (Fin L)) : Rival k A → Finset (Fin L) → ℝ
  | .inl _ => flagW b P A
  | .inr a => favorW b P α A a.1

def order (b : ℕ) (P α : ℕ → ℕ → ℝ) (A : Finset (Fin L)) (θ : Rival k A) : Perm (Fin L) → ℝ :=
  fillLaw b (weightOf b P α A θ)

/-- The last place that shares the unit. -/
def bar (b : ℕ) (A : Finset (Fin L)) : Rival k A → Voter k × Perm (Fin L) → ℕ
  | .inl a, x => if x.1 a.1 = a.2 then a.1.val else r+b
  | .inr a, x => if Alone b A a.1 x.2 then r+(x.2.symm a.1).val else r+b

def own (o : ℕ) : Rival k A → Cand k L o
  | .inl a => .inl a
  | .inr a => .inr (.inl a.1)

def price (x : Fin r → ℝ) (y : ℝ) : Rival k A → ℝ
  | .inl a => x a.1
  | .inr _ => y

/-- Mean over the voters whose pool order follows ρ. -/
def mean (k : Fin r → ℕ) (ρ : Perm (Fin L) → ℝ) (φ : Voter k × Perm (Fin L) → ℝ) : ℝ :=
  ∑ x, spread k ρ x * φ x

theorem bar_le (θ : Rival k A) (x : Voter k × Perm (Fin L)) : bar b A θ x ≤ r+b := by
  rcases θ with a | a
  · change (if x.1 a.1 = a.2 then a.1.val else r+b) ≤ r+b
    split
    · have := a.1.isLt; omega
    · exact le_rfl
  · change (if Alone b A a.1 x.2 then r+(x.2.symm a.1).val else r+b) ≤ r+b
    split
    · rename_i h
      obtain ⟨i,hi,hia⟩ := mem_lead.mp h.1
      have : x.2.symm a.1 = i := by rw [← hia,Equiv.symm_apply_apply]
      rw [this]; omega
    · exact le_rfl

section means
variable {ρ : Perm (Fin L) → ℝ}

theorem spread_nonneg (h : ∀ G, 0 ≤ ρ G) (x : Voter k × Perm (Fin L)) : 0 ≤ spread k ρ x :=
  mul_nonneg (by positivity) (h _)

theorem voters_pos (hk : ∀ i, 0 < k i) : (Fintype.card (Voter k):ℝ) ≠ 0 := by
  have : ∀ i, Nonempty (Fin (k i)) := fun i => ⟨⟨0,hk i⟩⟩
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem mean_mono (h : ∀ G, 0 ≤ ρ G) {φ ψ : Voter k × Perm (Fin L) → ℝ} (hφ : ∀ x, φ x ≤ ψ x) :
    mean k ρ φ ≤ mean k ρ ψ :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hφ x) (spread_nonneg h x)

theorem mean_add (φ ψ : Voter k × Perm (Fin L) → ℝ) :
    mean k ρ (fun x => φ x + ψ x) = mean k ρ φ + mean k ρ ψ := by
  simp only [mean,mul_add,sum_add_distrib]

theorem mean_pool (hk : ∀ i, 0 < k i) (φ : Perm (Fin L) → ℝ) :
    mean k ρ (fun x => φ x.2) = ∑ G, ρ G * φ G := by
  have hn := voters_pos hk
  unfold mean spread
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [sum_const,card_univ,nsmul_eq_mul,mul_sum]
  refine sum_congr rfl fun G _ => ?_
  field_simp

theorem voter_count (i : Fin r) (c : Fin (k i)) :
    ((univ.filter fun g : Voter k => g i = c).card:ℝ) * k i = Fintype.card (Voter k) := by
  have h6 : (univ.filter fun g : Voter k => g i = c) =
      Fintype.piFinset fun j => if h : j = i then {h ▸ c} else univ := by
    ext g
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj]
    · intro h
      simpa using h i
  rw [h6,Fintype.card_piFinset,Fintype.card_pi]
  rw [← mul_prod_erase univ (fun j => Fintype.card (Fin (k j))) (mem_univ i),
    ← mul_prod_erase univ _ (mem_univ i)]
  rw [dif_pos rfl,card_singleton,one_mul,Fintype.card_fin]
  rw [prod_congr rfl fun j hj => by rw [dif_neg (mem_erase.mp hj).1,card_univ]]
  push_cast; ring

/-- The member chosen from a group is independent of the order of the pool. -/
theorem mean_pick (hk : ∀ i, 0 < k i) (i : Fin r) (c : Fin (k i)) (φ : Perm (Fin L) → ℝ) :
    mean k ρ (fun x => (if x.1 i = c then 1 else 0) * φ x.2) = 1/(k i:ℝ) * ∑ G, ρ G * φ G := by
  have hn := voters_pos hk
  have hki : (k i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hk i).ne'
  have hc := voter_count (k:=k) i c
  unfold mean spread
  rw [Fintype.sum_prod_type]
  have h1 (g : Voter k) : ∑ G : Perm (Fin L), 1/(Fintype.card (Voter k):ℝ) * ρ G *
      ((if g i = c then 1 else 0) * φ G) =
      (if g i = c then 1 else 0) * (1/(Fintype.card (Voter k):ℝ) * ∑ G, ρ G * φ G) := by
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun G _ => by ring
  dsimp only
  simp only [h1]
  rw [← sum_mul,sum_boole,← hc]
  have h2 : ((univ.filter fun g : Voter k => g i = c).card:ℝ) ≠ 0 := by
    intro h; rw [h,zero_mul] at hc; exact hn hc.symm
  field_simp

end means

/-- One guarantee for each rival, combined with the lottery that serves all of them. -/
theorem hide_bound (e : Cand k L o ≃ Fin m) (hk : ∀ i, 0 < k i) (hbL : b ≤ L) (ho : 0 < o)
    (hρ : ∀ (θ : Rival k A) G, 0 ≤ order b P α A θ G)
    (hρ1 : ∀ θ : Rival k A, ∑ G, order b P α A θ G = 1)
    {F₀ : Entries (Fin m) → ℝ} (hF₀ : Falls d F₀) {lam : ℝ} (hl : 0 ≤ lam)
    (hcov : ∀ (θ : Rival k A) (E : Entries (Fin m)), Consistent E → E.card ≤ d →
      blend e b (chance (order b P α A θ)) E ≤ lam * F₀ E)
    {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) {y : ℝ} (hy : 0 ≤ y) {W : ℝ}
    (hW : ∀ c : Cand k L o, ∑ θ : Rival k A, price x y θ *
      mean k (order b P α A θ) (fun v => share b (bar b A θ v) v c) ≤ W)
    {F : ℝ} (hF : F ∈ factors T m (perDraw d)) :
    ∑ θ : Rival k A, price x y θ *
      mean k (order b P α A θ) (fun v => share b (bar b A θ v) v (own o θ)) ≤
        F * (lam^T * W) := by
  classical
  have hz (θ : Rival k A) : 0 ≤ price x y θ := by
    rcases θ with a | a
    · exact hx _
    · exact hy
  have hs (θ : Rival k A) (v) : 0 ≤ spread k (order b P α A θ) v := spread_nonneg (hρ θ) v
  have hs1 (θ : Rival k A) : ∑ v, spread k (order b P α A θ) v = 1 := by
    have := mean_pool (ρ:=order b P α A θ) hk fun _ => 1
    simp only [mean,mul_one,hρ1] at this
    exact this
  have hcov' (θ : Rival k A) (E : Entries (Fin m)) (hE : (places E).card ≤ d) :
      hit (spread k (order b P α A θ)) (shown e b) E ≤ lam * F₀ E := by
    by_cases hc : Consistent E
    · unfold hit
      rw [hit_blend]
      exact hcov θ E hc (by rw [← hc.places_card]; exact hE)
    · refine (le_of_eq ?_).trans (mul_nonneg hl (hF₀.nonneg E))
      unfold hit
      exact sum_eq_zero fun v _ => by rw [if_neg fun h => hc (matches_consistent h),mul_zero]
  have hmain := real_guarantee (w:=fun θ : Rival k A => spread k (order b P α A θ)) hs hs1 hF
    (B:=shown e b) (u:=fun θ v c => share b (bar b A θ v) v (e.symm c))
    (fun θ v => share_agrees e hbL ho (bar_le θ v) v) (fun θ => e (own o θ)) hz
    (U:=lam^T*W) fun ρ => ?_
  · simp only [Equiv.symm_apply_apply] at hmain
    exact hmain
  · obtain ⟨q,hq0,hq1,hq⟩ := shared_lottery (T:=T) hF₀ (shown e b) ρ
    have hlT : 0 ≤ lam^T := pow_nonneg hl T
    have hmean0 (θ : Rival k A) (c : Fin m) :
        0 ≤ ∑ v, spread k (order b P α A θ) v * share b (bar b A θ v) v (e.symm c) :=
      sum_nonneg fun v _ => mul_nonneg (hs θ v) (share_nonneg _ _ _)
    calc _ ≤ ∑ θ : Rival k A, price x y θ * ∑ c, lam^T*q c *
          ∑ v, spread k (order b P α A θ) v * share b (bar b A θ v) v (e.symm c) :=
          sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_right (hq _ (hs θ) lam (hcov' θ) c) (hmean0 θ c)) (hz θ)
      _ = lam^T * ∑ c, q c * ∑ θ : Rival k A, price x y θ *
          ∑ v, spread k (order b P α A θ) v * share b (bar b A θ v) v (e.symm c) := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun v _ => by ring
      _ ≤ lam^T * ∑ c, q c * W := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (hW (e.symm c)) (hq0 c)) hlT
      _ ≤ _ := by
          rw [← sum_mul]
          have hW0 : 0 ≤ W := by
            refine le_trans ?_ (hW (.inr (.inr ⟨0,ho⟩)))
            exact sum_nonneg fun θ _ => mul_nonneg (hz θ)
              (sum_nonneg fun v _ => mul_nonneg (hs θ v) (share_nonneg _ _ _))
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hW0 hq1) hlT

#print axioms JointRanks.Hide.hide_bound
end JointRanks.Hide
