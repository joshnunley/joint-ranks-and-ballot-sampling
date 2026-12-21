import Aggregated
import Domination

/-! Ranks are zero based internally. The denominator and degree use j = k + 1.
The charged ranks are the first r and the following n. A position after
J = r + n has charge zero, with a single uniform allowance for truncation. -/
noncomputable section
namespace JointRanks
open Finset
variable {D r n m k : ℕ} {z : ℕ → ℝ}

def rankCharge (D r n : ℕ) (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < r then max (1 - collected z (k+1)) 0 / ((k:ℝ)+1)
  else if k < r+n then
    let ρ := max (1-collected z r) 0
    tail (degreeAt D ((k:ℝ)+1)) ρ (z k) ((k:ℝ)+1)
      (collected (fun i => factor ρ (z (r+i))) (k-r))
  else 0

def omitCost (m J : ℕ) : ℝ := if J < m then 1/(J:ℝ) else 0

theorem omit_nonneg (m J : ℕ) : 0 ≤ omitCost m J := by
  unfold omitCost
  split <;> positivity

theorem collected_nonneg (hz : ∀ i, 0 ≤ z i) (t : ℕ) : 0 ≤ collected z t :=
  sum_nonneg fun i _ => hz i

theorem rank_bounds (hd : 0 < D) (hz : ∀ i, 0 ≤ z i) :
    0 ≤ rankCharge D r n z k ∧ rankCharge D r n z k ≤ 1 := by
  have hj : 0 < (k:ℝ)+1 := by positivity
  unfold rankCharge
  split
  · exact ⟨div_nonneg (le_max_right _ _) hj.le,
      (div_le_one hj).mpr (max_le (by linarith [collected_nonneg hz (k+1)]) hj.le)⟩
  split
  · let ρ := max (1-collected z r) 0
    have hρ : 0 ≤ ρ := le_max_right _ _
    have h1 : ρ ≤ 1 := max_le (sub_le_self _ (collected_nonneg hz r)) zero_le_one
    have hb (i : ℕ) (_ : i < k-r) :
        0 ≤ factor ρ (z (r+i)) ∧ factor ρ (z (r+i)) ≤ 1 := by
      rcases hρ.eq_or_lt with h|h
      · simp [← h, factor, clip]
      exact ⟨(factor_bounds h (hz _)).1, (factor_bounds h (hz _)).2.1⟩
    obtain ⟨hs,hs'⟩ := collected_bounds hb
    have hc : ((k-r:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.sub_le k r
    obtain ⟨hp,hp',_⟩ := kernel_bounds (degree_bounds hd hj).1
      (div_nonneg hs hj.le) ((div_le_one hj).mpr (hs'.trans (by linarith)))
    have hx : 0 ≤ clip ρ (z k) := le_min (div_nonneg (hz k) hρ) zero_le_one
    have hx' : clip ρ (z k) ≤ 1 := min_le_right _ _
    have hn := div_nonneg (mul_nonneg hρ (sub_nonneg.mpr hx')) hj.le
    exact ⟨mul_nonneg hn hp, (mul_le_of_le_one_right hn hp').trans
      ((div_le_one hj).mpr ((mul_le_of_le_one_right hρ (sub_le_self 1 hx)).trans
        (h1.trans (by linarith))))⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem rank_dominates (hd : 0 < D) (hz : ∀ i, 0 ≤ z i)
    (hj : 0 < r+n) (hk : k < m) :
    max (1-collected z (k+1)) 0 / ((k:ℝ)+1) ≤
      rankCharge D r n z k + omitCost m (r+n) := by
  have h : 0 < (k:ℝ)+1 := by positivity
  unfold rankCharge
  split
  · exact le_add_of_nonneg_right (omit_nonneg _ _)
  next hkr =>
    split
    · apply le_add_of_le_of_nonneg _ (omit_nonneg _ _)
      have eq : collected z (k+1) = collected z r +
          (∑ i ∈ range (k-r), z (r+i)) + z k := by
        unfold collected
        rw [sum_range_succ, ← sum_range_add, Nat.add_sub_of_le (le_of_not_gt hkr)]
      rw [eq]
      have hc : ((k-r:ℕ):ℝ) ≤ (k:ℝ) := by exact_mod_cast Nat.sub_le k r
      exact shortfall (degree_bounds hd h).1 h (degree_bounds hd h).2.2.1 (hz k)
        (range (k-r)) (fun i => z (r+i)) (fun _ _ => hz _)
        (by rw [card_range]; linarith)
    next hkn =>
      have he : r+n ≤ k := le_of_not_gt hkn
      rw [zero_add,omitCost,if_pos (he.trans_lt hk)]
      refine (div_le_div_of_nonneg_right (max_le
        (sub_le_self _ (collected_nonneg hz (k+1))) zero_le_one) h.le).trans ?_
      exact one_div_le_one_div_of_le (by positivity)
        ((Nat.cast_le.mpr he).trans (by linarith))

#print axioms rank_bounds
#print axioms rank_dominates
end JointRanks
