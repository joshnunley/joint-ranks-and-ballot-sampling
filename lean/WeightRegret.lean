import WeightUpdate

/-! Compare a fixed rival to the endogenous sequence of lotteries.
No law for the rounded charges or stochastic assumption is needed. -/
noncomputable section
namespace JointRanks
open Finset
variable {A : Type} [Fintype A] {η : ℝ} {g : ℕ → A → ℝ}

theorem update_regret (hη : 0 < η) (hg : ∀ t a, 0 ≤ g t a)
    (hb : ∀ t a, g t a ≤ 2) (T : ℕ) (a : A) :
    η * (∑ t ∈ range T, g t a) ≤
      η * (∑ t ∈ range T, ∑ i, prob (weights η g t) i * g t i) +
        (T:ℝ)*(2*η^2) + Real.log (Fintype.card A) := by
  let w := weights η g
  have hp (t : ℕ) (i : A) : 0 < w t i := weight_pos hη hg t i
  have hl (t : ℕ) : η * g t a - 2*η^2 ≤
      Real.log (w (t+1) a) - Real.log (w t a) :=
    individual_increment hη (hp t a) (hg t a) (hb t a)
  have hu (t : ℕ) : Real.log (∑ i, w (t+1) i) - Real.log (∑ i, w t i) ≤
      η * (∑ i, prob (w t) i * g t i) :=
    log_increment hη (hp t) (hg t) a
  have h1 := sum_le_sum (s:=range T) fun t _ => hl t
  have h2 := sum_le_sum (s:=range T) fun t _ => hu t
  have ht := Real.log_le_log (hp T a)
    (single_le_sum (s:=univ) (f:=w T) (fun i _ => (hp T i).le) (mem_univ a))
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,
    sum_range_sub (fun t => Real.log (w t a))] at h1
  rw [sum_range_sub (fun t => Real.log (∑ i, w t i)),← mul_sum] at h2
  have h0 : w 0 = fun _ => 1 := rfl
  rw [h0,Real.log_one] at h1
  rw [h0,sum_const,card_univ,nsmul_eq_mul,mul_one] at h2
  change η * _ ≤ η * (∑ t ∈ range T, ∑ i, prob (w t) i * g t i) + _ + _
  linarith only [h1,h2,ht]

theorem average_regret (hg : ∀ t a, 0 ≤ g t a) (hb : ∀ t a, g t a ≤ 2)
    {m : ℝ} (hm : m = Fintype.card A) (hm' : 0 < m) {T : ℕ} (ht : 0 < T) (a : A) :
    (∑ t ∈ range T, g t a) / T ≤
      (∑ t ∈ range T, ∑ i, prob (weights (1/m) g t) i * g t i) / T +
        2/m + m * Real.log m / T := by
  have h := update_regret (one_div_pos.mpr hm') hg hb T a
  rw [← hm] at h
  have hp : 0 < (T:ℝ) := by positivity
  rw [div_le_iff₀ hp]
  apply (mul_le_mul_iff_of_pos_left (one_div_pos.mpr hm')).mp
  apply h.trans_eq
  field_simp

#print axioms update_regret
#print axioms average_regret
end JointRanks
