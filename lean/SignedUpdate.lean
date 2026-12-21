import SampleStep

/-! A deterministic bound for the switch at two. The increments need
only an upper bound. No sign condition or stochastic hypothesis is used. -/
noncomputable section
namespace JointRanks
open Finset
variable {A : Type} [Fintype A] [Nonempty A] {η l : ℝ}

def scores (η : ℝ) (Z : ℕ → A → ℝ) (t : ℕ) (i : A) := η * ∑ k ∈ range t, Z k i

def online (l η : ℝ) (Z : ℕ → A → ℝ) (t : ℕ) := predict 2 l (scores η Z t)

theorem online_regret (hl : 0 < l) (hη : 0 < η) (Z : ℕ → A → ℝ) (T : ℕ)
    (h0 : ∀ t < T, ∀ i, 1 ≤ online l η Z t i → Z t i = 0)
    (h1 : ∀ t < T, ∀ i, η*Z t i ≤ 1) (a : A) :
    l * (∑ t ∈ range T, Z t a) ≤
      (∑ t ∈ range T, ∑ i, online l η Z t i * Z t i) + 2*l/η +
        η/2 * (∑ t ∈ range T, ∑ i, (Z t i)^2) := by
  let P (t) := capital 2 l (scores η Z t)
  have h2 : (0:ℝ) ≤ 2 := by norm_num
  have hstep (t) (ht : t ∈ range T) :
      P (t+1) - P t ≤ η*(∑ i, online l η Z t i * Z t i) +
      η^2/2*(∑ i, (Z t i)^2) := by
    have hu (i : A) (he : η * Z t i ≠ 0) :
        predict 2 l (scores η Z t) i < 2 ∧
        predict 2 l (scores η Z t) i + η*Z t i ≤ 2 := by
      have h : online l η Z t i < 1 := lt_of_not_ge fun h =>
        he (by rw [h0 t (mem_range.mp ht) i h,mul_zero])
      unfold online at h
      constructor <;> linarith only [h,h1 t (mem_range.mp ht) i]
    have hs : scores η Z (t+1) = fun i => scores η Z t i + η * Z t i := by
      funext i
      rw [scores,sum_range_succ,mul_add]
      rfl
    unfold P
    rw [hs,sub_le_iff_le_add',mul_sum,mul_sum,← sum_add_distrib]
    apply (capital_step h2 hl (scores η Z t) (fun i => η*Z t i) hu).trans
    apply add_le_add_right
    exact sum_le_sum fun i _ => le_of_eq (by unfold online; ring)
  have h := sum_le_sum hstep
  rw [sum_range_sub,sum_add_distrib,← mul_sum,← mul_sum] at h
  have hstart : P 0 ≤ 0 := by
    have he : scores η Z 0 = fun _ => 0 := by funext i; simp [scores]
    unfold P
    rw [he]
    exact capital_zero h2 hl
  have hend : l * (η * ∑ t ∈ range T, Z t a) ≤ P T + l*2 :=
    capital_lower h2 hl (scores η Z T) a
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [mul_add,mul_add,mul_div_cancel₀ _ hη.ne']
  linarith only [h,hstart,hend]

#print axioms online_regret
end JointRanks
