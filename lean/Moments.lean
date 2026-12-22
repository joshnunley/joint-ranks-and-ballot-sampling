import Stationary
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Leading behavior of the optimal infinite list and of its differences. After the
substitution y = s − 1 + √s z with s = √n, both integrands are bounded by a fixed
integrable function and tend to a Gaussian. -/
noncomputable section
namespace JointRanks.Stationary
open MeasureTheory Set Real Filter
open scoped Topology

/-- The integrand of the list for k = 0 and of its differences for k = 1. -/
def moment (k n : ℕ) (y : ℝ) : ℝ := exp (-y)*(y/(1+y))^n*(1/(1+y))^k

/-- The integrand after centering and scaling. -/
def scaled (k n : ℕ) (z : ℝ) : ℝ :=
  exp (2*√(n:ℝ)-1)*√(n:ℝ)^k*(Ioi (0:ℝ)).indicator (moment k n) (√(n:ℝ)-1+√√(n:ℝ)*z)

theorem log_two_terms {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) : log (1-w) ≤ -(w+w^2/2) := by
  have h := hasSum_pow_div_log_of_abs_lt_one (x:=w) (by rwa [abs_of_nonneg h0])
  have h2 := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) h
  norm_num [Finset.sum_range_succ] at h2
  linarith

theorem log_error {w : ℝ} (h0 : 0 ≤ w) (h1 : w < 1) :
    |w+w^2/2+log (1-w)| ≤ w^3/(1-w) := by
  have h := abs_log_sub_add_sum_range_le (x:=w) (by rwa [abs_of_nonneg h0]) 2
  norm_num [Finset.sum_range_succ,abs_of_nonneg h0] at h
  exact h

theorem square_split {s u : ℝ} (hu : 0 < u) : 2*s-u-s^2/u = -((u-s)^2/u) := by
  field_simp; ring

/-- The dominating function. -/
theorem moment_bound {k : ℕ} (hk : k ≤ 1) {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    ‖scaled k n z‖ ≤ 2*exp 1*(1+z^2)⁻¹ := by
  set s := √(n:ℝ) with hs
  have hs1 : 1 ≤ s := by rw [hs,one_le_sqrt]; exact_mod_cast hn
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < √s := sqrt_pos.mpr hs0
  have hr1 : 1 ≤ √s := one_le_sqrt.mpr hs1
  have hrr : √s*√s = s := mul_self_sqrt hs0.le
  have hns : (n:ℝ) = s^2 := (sq_sqrt (Nat.cast_nonneg n)).symm
  have hR : 0 ≤ 2*exp 1*(1+z^2)⁻¹ := by positivity
  unfold scaled
  rw [← hs]
  by_cases hy : s-1+√s*z ∈ Ioi (0:ℝ)
  swap
  · rw [indicator_of_notMem hy,mul_zero,norm_zero]; exact hR
  rw [indicator_of_mem hy]
  have hy0 : 0 < s-1+√s*z := hy
  set u := s+√s*z with hu
  have hu1 : 1 < u := by linarith
  have hu0 : 0 < u := by linarith
  have hyu : s-1+√s*z = u-1 := by rw [hu]; ring
  rw [hyu]
  unfold moment
  rw [show 1+(u-1) = u by ring,show (u-1)/u = 1-1/u by field_simp]
  have hw0 : 0 < 1/u := by positivity
  have hw1 : 1/u < 1 := (div_lt_one hu0).mpr hu1
  have hb : 0 < 1-1/u := by linarith
  have h1 : (1-1/u)^n ≤ exp (-(s^2/u)-(s/u)^2/2) := by
    rw [← exp_log (pow_pos hb n),log_pow,exp_le_exp,hns]
    have := mul_le_mul_of_nonneg_left (log_two_terms hw0.le hw1) (sq_nonneg s)
    refine this.trans_eq ?_
    field_simp
    ring
  have h2 : (s*(1/u))^k ≤ exp ((s/u)^2/2) := by
    rw [mul_one_div]
    have hp : 0 < s/u := by positivity
    have h3 := add_one_le_exp ((s/u)^2/2)
    interval_cases k
    · rw [pow_zero]; exact one_le_exp (by positivity)
    · rw [pow_one]; nlinarith [sq_nonneg (s/u-1)]
  have h4 : 1-|z| ≥ -((u-s)^2/u) := by
    have h5 : (u-s)^2/u = s*z^2/u := by
      rw [hu,show s+√s*z-s = √s*z by ring,mul_pow,sq_sqrt hs0.le]
    rw [h5,ge_iff_le,neg_le_iff_add_nonneg]
    suffices h6 : |z|-1 ≤ s*z^2/u by linarith
    rw [le_div_iff₀ hu0]
    rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      have h7 : √s*z ≤ s*z := mul_le_mul_of_nonneg_right (by nlinarith) hz
      rcases le_total 1 z with h8 | h8
      · have h9 : (z-1)*u ≤ (z-1)*(s+s*z) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith
      · have h9 : (z-1)*u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le
        have : 0 ≤ s*z^2 := by positivity
        linarith
    · rw [abs_of_nonpos hz]
      have h7 : u ≤ s := by nlinarith
      rcases le_total 1 (-z) with h8 | h8
      · have h9 : (-z-1)*u ≤ (-z-1)*s := mul_le_mul_of_nonneg_left h7 (by linarith)
        nlinarith [sq_nonneg (z+1)]
      · have h9 : (-z-1)*u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hu0.le
        have : 0 ≤ s*z^2 := by positivity
        linarith
  have h5 : exp (1-|z|) ≤ 2*exp 1*(1+z^2)⁻¹ := by
    have h6 := quadratic_le_exp_of_nonneg (abs_nonneg z)
    rw [sq_abs] at h6
    rw [exp_sub,div_eq_mul_inv,mul_comm (2:ℝ),mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos 1).le
    rw [← div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (exp_pos _) (by positivity)]
    linarith [abs_nonneg z]
  refine le_trans ?_ h5
  rw [norm_of_nonneg (by positivity)]
  calc _ = exp (2*s-1)*exp (-(u-1))*(1-1/u)^n*(s*(1/u))^k := by rw [mul_pow]; ring
    _ ≤ exp (2*s-1)*exp (-(u-1))*exp (-(s^2/u)-(s/u)^2/2)*exp ((s/u)^2/2) := by gcongr
    _ = exp (2*s-u-s^2/u) := by rw [← exp_add,← exp_add,← exp_add]; congr 1; ring
    _ ≤ _ := by rw [square_split hu0,exp_le_exp]; exact h4

theorem root_atTop : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- The pointwise limit. -/
theorem scaled_limit (k : ℕ) (z : ℝ) :
    Tendsto (fun n => scaled k n z) atTop (𝓝 (exp (-1/2)*exp (-1*z^2))) := by
  have hs := root_atTop
  have hr : Tendsto (fun n : ℕ => √√(n:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp hs
  have hp : Tendsto (fun n : ℕ => 1+z/√√(n:ℝ)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=z)).div_atTop hr).const_add 1
  have he (n : ℕ) (hn : 0 < √(n:ℝ)) : √(n:ℝ)+√√(n:ℝ)*z = √(n:ℝ)*(1+z/√√(n:ℝ)) := by
    have hr0 : 0 < √√(n:ℝ) := sqrt_pos.mpr hn
    have h : √√(n:ℝ)*√√(n:ℝ) = √(n:ℝ) := mul_self_sqrt hn.le
    have h2 : √(n:ℝ)*(z/√√(n:ℝ)) = √√(n:ℝ)*z := by
      rw [← mul_div_assoc,div_eq_iff hr0.ne',← h]
      rw [h]; linear_combination (-z)*h
    rw [mul_add,mul_one,h2]
  have hu : Tendsto (fun n : ℕ => √(n:ℝ)+√√(n:ℝ)*z) atTop atTop := by
    refine (hs.atTop_mul_pos one_pos hp).congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    exact (he n hn).symm
  have hratio : Tendsto (fun n : ℕ => √(n:ℝ)/(√(n:ℝ)+√√(n:ℝ)*z)) atTop (𝓝 1) := by
    have hq := hp.inv₀ one_ne_zero
    rw [inv_one] at hq
    refine hq.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with n hn
    rw [he n hn,div_mul_eq_div_div,div_self hn.ne',one_div]
  have hw : Tendsto (fun n : ℕ => 1/(√(n:ℝ)+√√(n:ℝ)*z)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hu
  have herr : Tendsto (fun n : ℕ => (n:ℝ)*(1/(√(n:ℝ)+√√(n:ℝ)*z)+(1/(√(n:ℝ)+√√(n:ℝ)*z))^2/2
      +log (1-1/(√(n:ℝ)+√√(n:ℝ)*z)))) atTop (𝓝 0) := by
    have hb : Tendsto (fun n : ℕ => (√(n:ℝ)/(√(n:ℝ)+√√(n:ℝ)*z))^2*
        (1/(√(n:ℝ)+√√(n:ℝ)*z)/(1-1/(√(n:ℝ)+√√(n:ℝ)*z)))) atTop (𝓝 0) := by
      have h := (hratio.pow 2).mul (hw.div (hw.const_sub 1) (by norm_num))
      simpa using h
    refine squeeze_zero_norm' ?_ hb
    filter_upwards [hu.eventually_gt_atTop 1] with n hn
    have hu0 : 0 < √(n:ℝ)+√√(n:ℝ)*z := by linarith
    have h1 := log_error (w:=1/(√(n:ℝ)+√√(n:ℝ)*z)) (by positivity) ((div_lt_one hu0).mpr hn)
    rw [norm_mul,norm_natCast,norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)).trans_eq ?_
    nth_rewrite 1 [← sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
    ring
  have hE := (((hratio.const_mul (z^2)).neg).sub ((hratio.pow 2).div_const 2)).add herr
  have hF := ((continuous_exp.tendsto _).comp hE).mul (hratio.pow k)
  rw [one_pow,mul_one,one_pow,mul_one,add_zero,
    show -z^2-1/2 = -1/2+-1*z^2 by ring,exp_add] at hF
  refine hF.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 1,hs.eventually_gt_atTop 0] with n hn hs0
  have hy : √(n:ℝ)-1+√√(n:ℝ)*z ∈ Ioi (0:ℝ) := by rw [mem_Ioi]; linarith
  have hns : (n:ℝ) = √(n:ℝ)^2 := (sq_sqrt (Nat.cast_nonneg n)).symm
  have hsz : (√(n:ℝ)+√√(n:ℝ)*z-√(n:ℝ))^2 = √(n:ℝ)*z^2 := by
    rw [show √(n:ℝ)+√√(n:ℝ)*z-√(n:ℝ) = √√(n:ℝ)*z by ring,mul_pow,sq_sqrt hs0.le]
  unfold scaled moment
  rw [indicator_of_mem hy]
  simp only [Function.comp_apply]
  have hyu : √(n:ℝ)-1+√√(n:ℝ)*z = √(n:ℝ)+√√(n:ℝ)*z-1 := by ring
  rw [hyu]
  generalize hU : √(n:ℝ)+√√(n:ℝ)*z = u at *
  have hu0 : 0 < u := by linarith
  have hb : 0 < 1-1/u := sub_pos.mpr ((div_lt_one hu0).mpr hn)
  rw [show 1+(u-1) = u by ring,show (u-1)/u = 1-1/u by field_simp]
  have h1 := square_split (s:=√(n:ℝ)) hu0
  rw [hsz] at h1
  have h2 : (1-1/u)^n = exp (n*log (1-1/u)) := by rw [← log_pow,exp_log (pow_pos hb n)]
  have h3 : (n:ℝ)*(1/u+(1/u)^2/2+log (1-1/u)) =
      √(n:ℝ)^2/u+(√(n:ℝ)/u)^2/2+n*log (1-1/u) := by
    rw [mul_add,mul_add]
    nth_rewrite 1 2 [hns]
    ring
  rw [h2,h3,show exp (2*√(n:ℝ)-1)*√(n:ℝ)^k*(exp (-(u-1))*exp (n*log (1-1/u))*(1/u)^k) =
    exp (2*√(n:ℝ)-1)*exp (-(u-1))*exp (n*log (1-1/u))*(√(n:ℝ)/u)^k by
      rw [div_pow,div_pow,one_pow]; ring,← exp_add,← exp_add]
  congr 2
  linear_combination -h1

theorem moment_measurable (k n : ℕ) : Measurable (moment k n) := by unfold moment; fun_prop

theorem scaled_measurable (k n : ℕ) : Measurable (scaled k n) := by
  unfold scaled
  refine Measurable.const_mul ?_ _
  exact ((moment_measurable k n).indicator measurableSet_Ioi).comp (by fun_prop)

/-- The limiting Gaussian mass. -/
def peak : ℝ := exp (-1/2)*√π

theorem peak_pos : 0 < peak := mul_pos (exp_pos _) (sqrt_pos.mpr pi_pos)

theorem scaled_integral {k : ℕ} (hk : k ≤ 1) :
    Tendsto (fun n => ∫ z, scaled k n z) atTop (𝓝 peak) := by
  have h : ∫ z : ℝ, exp (-1/2)*exp (-1*z^2) = peak := by
    rw [integral_const_mul,integral_gaussian,div_one]; rfl
  rw [← h]
  refine tendsto_integral_of_dominated_convergence (fun z => 2*exp 1*(1+z^2)⁻¹)
    (fun n => (scaled_measurable k n).aestronglyMeasurable)
    (integrable_inv_one_add_sq.const_mul _) (fun n => ?_)
    (.of_forall fun z => scaled_limit k z)
  refine .of_forall fun z => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : scaled k 0 z = 0 := by
      unfold scaled
      rw [indicator_of_notMem (by norm_num),mul_zero]
    rw [h0,norm_zero]
    positivity
  · exact moment_bound hk hn z

theorem scaled_change (k : ℕ) {n : ℕ} : ∫ z, scaled k n z =
    exp (2*√(n:ℝ)-1)*√(n:ℝ)^k*(1/√√(n:ℝ)*∫ y in Ioi (0:ℝ), moment k n y) := by
  unfold scaled
  rw [integral_const_mul]
  congr 1
  have h1 := Measure.integral_comp_mul_left
    (fun y => (Ioi (0:ℝ)).indicator (moment k n) (√(n:ℝ)-1+y)) (√√(n:ℝ))
  rw [h1,integral_add_left_eq_self (fun y => (Ioi (0:ℝ)).indicator (moment k n) y),
    integral_indicator measurableSet_Ioi,smul_eq_mul,abs_of_nonneg (by positivity),one_div]

/-- x_n ~ √(πe) n^{1/4} e^{−2√n}. -/
theorem list_limit : Tendsto (fun n : ℕ => exp (2*√(n:ℝ)-1)/√√(n:ℝ)*x n) atTop (𝓝 peak) := by
  refine (scaled_integral (k:=0) (by omega)).congr fun n => ?_
  have h : x n = ∫ y in Ioi (0:ℝ), moment 0 n y := by simp only [x,weight,moment,pow_zero,mul_one]
  rw [scaled_change,h]
  ring

/-- The difference D_{n+1} ~ √(πe) n^{−1/4} e^{−2√n}. -/
theorem gap_limit : Tendsto (fun n : ℕ => exp (2*√(n:ℝ)-1)*√√(n:ℝ)*gap n) atTop (𝓝 peak) := by
  refine (scaled_integral (k:=1) le_rfl).congr' ?_
  filter_upwards [root_atTop.eventually_gt_atTop 0] with n hn
  have h : gap n = ∫ y in Ioi (0:ℝ), moment 1 n y := by simp only [gap_eq,moment,pow_one]
  have h2 : √(n:ℝ)*(1/√√(n:ℝ)) = √√(n:ℝ) := by
    rw [mul_one_div,div_sqrt]
  rw [scaled_change,h,pow_one]
  linear_combination (exp (2*√(n:ℝ)-1)*∫ y in Ioi (0:ℝ), moment 1 n y)*h2

#print axioms JointRanks.Stationary.list_limit
#print axioms JointRanks.Stationary.gap_limit
end JointRanks.Stationary
