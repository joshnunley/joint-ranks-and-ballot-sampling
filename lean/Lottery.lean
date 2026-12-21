import WeightRegret
import Mathlib.Algebra.BigOperators.Field

/-! Uniform correction of the mean trial measure. The shortfall is
an upper bound valid for each underlying welfare vector, so this
certificate holds simultaneously over all profiles giving those data. -/
noncomputable section
namespace JointRanks
open Finset
variable {A : Type} [Fintype A] {T : ℕ} {y g : ℕ → A → ℝ} {u : A → ℝ}
    {l b e : ℝ}

def mean (T : ℕ) (y : ℕ → A → ℝ) (a : A) := (∑ t ∈ range T, y t a) / T

def lottery (l b : ℝ) (T : ℕ) (y : ℕ → A → ℝ) (a : A) :=
  (mean T y a + b) / (l + Fintype.card A * b)

theorem mean_mass (ht : 0 < T) (h : ∀ t < T, ∑ i, y t i = l) :
    ∑ i, mean T y i = l := by
  unfold mean
  rw [← sum_div,sum_comm]
  rw [sum_congr rfl (fun t hi => h t (mem_range.mp hi)),sum_const,card_range,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem mean_short (ht : 0 < T)
    (h : ∀ t < T, ∀ a, u a - (∑ i, y t i * u i) ≤ g t a + e)
    (hb : ∀ a, mean T g a + e ≤ b) (a : A) :
    u a - (∑ i, mean T y i * u i) ≤ b := by
  have hp : 0 < (T:ℝ) := by positivity
  have hh := sum_le_sum (s:=range T) fun t hi => h t (mem_range.mp hi) a
  rw [sum_sub_distrib,sum_add_distrib,sum_const,sum_const,card_range,
    nsmul_eq_mul,nsmul_eq_mul,sum_comm] at hh
  apply le_trans _ (hb a)
  unfold mean
  simp only [div_mul_eq_mul_div]
  simp_rw [← sum_mul] at hh
  rw [← sum_div]
  field_simp
  linarith only [hh]

theorem lottery_trial (ht : 0 < T) (hl : 0 < l) (hb : 0 ≤ b)
    (hy : ∀ t < T, ∀ i, 0 ≤ y t i) (hy' : ∀ t < T, ∑ i, y t i = l) :
    (∀ i, 0 ≤ lottery l b T y i) ∧ (∑ i, lottery l b T y i) = 1 ∧
    ∀ u : A → ℝ, (∑ i, u i) = 1 →
      (∀ a, u a - (∑ i, mean T y i * u i) ≤ b) →
      ∀ a, u a ≤ (l + Fintype.card A * b) * ∑ i, lottery l b T y i * u i := by
  have hd : 0 < l + Fintype.card A * b := by positivity
  refine ⟨fun i => ?_,?_,fun u hu h a => ?_⟩
  · have hm : 0 ≤ mean T y i :=
      div_nonneg (sum_nonneg fun t hi => hy t (mem_range.mp hi) i) (by positivity)
    unfold lottery
    positivity
  · unfold lottery
    rw [← sum_div,sum_add_distrib,mean_mass ht hy',sum_const,card_univ,nsmul_eq_mul,
      div_self hd.ne']
  · have he (i : A) : (l + Fintype.card A * b) * (lottery l b T y i * u i) =
        mean T y i * u i + b * u i := by
      unfold lottery
      rw [← mul_assoc,mul_div_cancel₀ _ hd.ne',add_mul]
    rw [mul_sum]
    simp_rw [he]
    rw [sum_add_distrib,← mul_sum,hu,mul_one]
    linarith only [h a]

#print axioms mean_mass
#print axioms mean_short
#print axioms lottery_trial
end JointRanks
