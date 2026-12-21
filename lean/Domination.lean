import KernelCharge

/-! Pointwise comparison with the shortfall after the first r positions.
A zero residual is included. -/
noncomputable section
open Finset
namespace JointRanks

theorem tail_dominates {s : ℕ} {ρ x j : ℝ} (hs : 0 < s) (hj : 0 < j)
    (hsize : (s:ℝ)^2 - 1 ≤ 3*j/4) (hr : 0 ≤ ρ) (hx : 0 ≤ x)
    {R : Type*} (D : Finset R) (y : R → ℝ) (hy : ∀ i ∈ D, 0 ≤ y i)
    (hc : (D.card:ℝ) ≤ j) :
    max (ρ - x - ∑ i ∈ D, y i) 0 / j ≤
      tail s ρ x j (∑ i ∈ D, factor ρ (y i)) := by
  have hy' := sum_nonneg hy
  rcases hr.eq_or_lt with h|h
  · rw [← h,max_eq_right (by linarith : 0 - x - ∑ i ∈ D, y i ≤ 0)]
    simp [tail]
  let S := ∑ i ∈ D, factor ρ (y i)
  have e (i : R) (hi : i ∈ D) := factor_bounds h (hy i hi)
  have h0 : 0 ≤ S := sum_nonneg fun i hi => (e i hi).1
  have h1 : S ≤ j := by
    have ht : S ≤ ∑ _i ∈ D, (1:ℝ) := sum_le_sum fun i hi => (e i hi).2.1
    exact ht.trans (by simpa using hc)
  have hsum : ρ * S ≤ 4 * ∑ i ∈ D, y i := by
    unfold S
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun i hi => (e i hi).2.2
  have hz : 0 ≤ clip ρ x := le_min (div_nonneg hx hr) zero_le_one
  have hz' : clip ρ x ≤ 1 := min_le_right _ _
  have hx' : ρ * clip ρ x ≤ x := (le_div_iff₀' h).mp (min_le_left _ _)
  have e₁ := minorant (Y:=(∑ i ∈ D, y i)/ρ) hs hj hsize hz hz' h0 h1
    (by rw [← mul_div_assoc]; exact (le_div_iff₀' h).mpr hsum)
  have e₂ := mul_le_mul_of_nonneg_left e₁ hr
  rw [mul_max_of_nonneg _ _ hr,mul_zero,mul_sub, mul_div_cancel₀ _ h.ne',mul_sub,mul_one] at e₂
  unfold tail
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hj.le
  rw [mul_assoc]
  exact (max_le_max (by linarith : ρ-x-(∑ i ∈ D, y i) ≤
    ρ-ρ*clip ρ x-(∑ i ∈ D, y i)) le_rfl).trans e₂

/-- In the shortfall expression a negative initial remainder can be
truncated to zero before applying the tail lemma. -/
theorem shortfall {s : ℕ} {u x j : ℝ} (hs : 0 < s) (hj : 0 < j)
    (hsize : (s:ℝ)^2 - 1 ≤ 3*j/4) (hx : 0 ≤ x)
    {R : Type*} (D : Finset R) (y : R → ℝ) (hy : ∀ i ∈ D, 0 ≤ y i)
    (hc : (D.card:ℝ) ≤ j) :
    max (1 - (u + (∑ i ∈ D, y i) + x)) 0 / j ≤
    tail s (max (1-u) 0) x j (∑ i ∈ D, factor (max (1-u) 0) (y i)) := by
  apply le_trans _ (tail_dominates hs hj hsize (le_max_right (1-u) 0) hx D y hy hc)
  exact div_le_div_of_nonneg_right (max_le_max (by linarith [le_max_left (1-u) (0:ℝ)]) le_rfl) hj.le

#print axioms tail_dominates
#print axioms shortfall
end JointRanks
