import BallotTrial

/-! Trial i uses mass i+1. The least index among the minimizers is a
function of the prices alone, so the tie rule also respects the tables. -/
noncomputable section
namespace JointRanks
section
open Finset Classical
variable {m : ℕ} [NeZero m] {Ω : Type} [Fintype Ω]
    (b : Ω → Equiv.Perm (Fin m)) (p : Ω → ℝ) (D r n T : ℕ)

def mass (i : Fin m) : ℝ := (i.val:ℝ)+1

def price (i : Fin m) : ℝ := mass i + m * pad b p D r n (mass i) T

def minimizers (c : Fin m → ℝ) := univ.filter (fun i => ∀ j, c i ≤ c j)

theorem has_minimum (c : Fin m → ℝ) : (minimizers c).Nonempty := by
  obtain ⟨i,hi,h⟩ := exists_min_image univ c univ_nonempty
  exact ⟨i,mem_filter.mpr ⟨hi,fun j => h j (mem_univ _)⟩⟩

def leastTrial (c : Fin m → ℝ) := (minimizers c).min' (has_minimum c)

theorem least_trial (c : Fin m → ℝ) (j : Fin m) :
    c (leastTrial c) ≤ c j ∧ (c j ≤ c (leastTrial c) → leastTrial c ≤ j) := by
  have h := (mem_filter.mp (min'_mem _ (has_minimum c))).2
  exact ⟨h j,fun hj => min'_le _ j (mem_filter.mpr ⟨mem_univ _,fun i => hj.trans (h i)⟩)⟩

def decision : ℝ × (Fin m → ℝ) :=
  let i := leastTrial (price b p D r n T)
  (price b p D r n T i, output b p D r n (mass i) T)

theorem matching_decisions {Ω' : Type} [Fintype Ω'] (b' : Ω' → Equiv.Perm (Fin m))
    (q : Ω' → ℝ) (e : ∀ l, gain b p D r n l = gain b' q D r n l) :
    decision b p D r n T = decision b' q D r n T := by
  have ec : price b p D r n T = price b' q D r n T := by
    funext i
    simp only [price,pad,e]
  simp only [decision,ec,output,pad,e]

theorem decision_visible {q : Ω → ℝ} {d : ℕ} (hd : 0 < D)
    (hu : r+D ≤ d) (hm : d ≤ m) (h : exactTables b p q d) :
    decision b p D r n T = decision b q D r n T := by
  exact matching_decisions b p D r n T b q (fun l => gain_visible b p D r n l hd hu hm h)

def finiteBound (m D r n T : ℕ) (l : ℝ) : ℝ :=
  l + m * (V (allowance ((r:ℝ)+1) (r+n:ℕ) D / 4)/l +
    1/m + 2/m + m * Real.log m / T + omitCost m (r+n))

theorem chosen_trial (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (ht : 0 < T) (hd : 0 < D) (hj : 0 < r+n) (h : r+n ≤ m) :
    let w := decision b p D r n T
    (∀ i, 0 ≤ w.2 i) ∧ (∑ i, w.2 i) = 1 ∧
    (∀ j : Fin m, w.1 ≤ finiteBound m D r n T (mass j)) ∧
    ∀ u : Ω → Fin m → ℝ, (∀ ω, agrees (b ω) (u ω)) →
      ∀ a, avg p u a ≤ w.1 * ∑ i, w.2 i * avg p u i := by
  have hm (j : Fin m) : 0 < mass j := by unfold mass; positivity
  have hb (j) := ballot_trial b p D r n (mass j) T hp hs ht (hm j) hd hj h
  obtain ⟨h0,h1,_,hw⟩ := hb (leastTrial (price b p D r n T))
  refine ⟨h0,h1,fun j => ?_,hw⟩
  exact (least_trial (price b p D r n T) j).1.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hb j).2.2.1 (Nat.cast_nonneg m)) _)

end

#print axioms least_trial
#print axioms matching_decisions
#print axioms decision_visible
#print axioms chosen_trial
end JointRanks
