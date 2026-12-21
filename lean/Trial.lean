import Lottery

/-! From the rounded response estimate and per-rival shortfalls, obtain
the actual probabilities, welfare comparison and a deterministic price.
T and the rounding tolerance are free in this finite statement. -/
noncomputable section
namespace JointRanks
open Finset
variable {A : Type} [Fintype A] {T : ℕ} {g : ℕ → A → ℝ}
    {l b e C m : ℝ}

def trialMeasure (l m : ℝ) (g : ℕ → A → ℝ) (t : ℕ) (i : A) :=
  l * prob (weights (1/m) g t) i

theorem trial_certificate (ht : 0 < T) (hl : 0 < l) (he : 0 ≤ e)
    (hm : m = Fintype.card A) (hm' : 0 < m)
    (hg : ∀ t i, 0 ≤ g t i) (hg' : ∀ t i, g t i ≤ 2)
    (hcost : ∀ t < T, (∑ i, prob (weights (1/m) g t) i * g t i) ≤ C)
    (hb : ∀ i, mean T g i + e ≤ b) (ha : ∃ i, b = mean T g i + e) :
    let y := trialMeasure l m g
    let p := lottery l b T y
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    b ≤ C + 2/m + m * Real.log m / T + e ∧
    ∀ u : A → ℝ, (∑ i, u i) = 1 →
      (∀ t < T, ∀ a, u a - (∑ i, y t i * u i) ≤ g t a + e) →
      ∀ a, u a ≤ (l + m * b) * ∑ i, p i * u i := by
  obtain ⟨a,ha⟩ := ha
  have hη := one_div_pos.mpr hm'
  have hw := weight_pos hη hg
  have ht' : 0 < (T:ℝ) := by positivity
  have hy (t) (_ : t < T) (i) : 0 ≤ trialMeasure l m g t i :=
    mul_nonneg hl.le (div_nonneg (hw t i).le (total_pos (hw t) a).le)
  have hy' (t) (_ : t < T) : ∑ i, trialMeasure l m g t i = l := by
    unfold trialMeasure prob
    rw [← mul_sum,← sum_div,div_self (total_pos (hw t) a).ne',mul_one]
  have hb' : 0 ≤ b := ha.symm ▸ add_nonneg
    (show 0 ≤ mean T g a from div_nonneg (sum_nonneg fun i _ => hg i a) ht'.le) he
  obtain ⟨hp,hs,hh⟩ := lottery_trial ht hl hb' hy hy'
  refine ⟨hp,hs,?_,fun u hu h i => ?_⟩
  · rw [ha]
    apply add_le_add_left
    apply (average_regret hg hg' hm hm' ht a).trans
    have hv := sum_le_sum (s:=range T) fun t hi => hcost t (mem_range.mp hi)
    rw [sum_const,card_range,nsmul_eq_mul] at hv
    have hv' := div_le_div_of_nonneg_right hv ht'.le
    rw [mul_div_cancel_left₀ _ ht'.ne'] at hv'
    linarith only [hv']
  · have hp' := hh u hu (mean_short ht h hb) i
    rwa [← hm] at hp'

#print axioms trial_certificate
end JointRanks
