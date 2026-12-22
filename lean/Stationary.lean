import SampleCompare
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The infinite optimal list of Section 2. Entry j is the mean of
(Y/(1+Y))^j for an exponential variable Y of mean one. The successive
differences solve the stationarity equations, and V(0) is half the first
difference, which is the integral formula for the constant C. -/
noncomputable section
namespace JointRanks.Stationary
open MeasureTheory Set Real Filter
open scoped Topology

def weight (j : ℕ) (y : ℝ) : ℝ := exp (-y) * (y/(1+y))^j
def x (j : ℕ) : ℝ := ∫ y in Ioi (0:ℝ), weight j y
/-- The difference written D_{i+1} in the paper. -/
def gap (i : ℕ) : ℝ := x i - x (i+1)

theorem frac_bounds {y : ℝ} (hy : 0 < y) : 0 < y/(1+y) ∧ y/(1+y) < 1 :=
  ⟨by positivity,(div_lt_one (by linarith)).mpr (by linarith)⟩

theorem exp_int : IntegrableOn (fun y : ℝ => exp (-y)) (Ioi 0) := by
  simpa using exp_neg_integrableOn_Ioi 0 one_pos

theorem weight_int (j : ℕ) : IntegrableOn (weight j) (Ioi 0) := by
  refine exp_int.mono' (Measurable.aestronglyMeasurable (by unfold weight; fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun y hy => ?_)
  have h := frac_bounds hy
  have hp : 0 ≤ (y/(1+y))^j := pow_nonneg h.1.le j
  rw [weight,norm_of_nonneg (mul_nonneg (exp_pos _).le hp)]
  exact mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ h.1.le h.2.le)

theorem x_zero : x 0 = 1 := by
  simp only [x,weight,pow_zero,mul_one]
  exact integral_exp_neg_Ioi_zero

theorem pos_integral {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) (h : ∀ y, 0 < y → 0 < f y) :
    0 < ∫ y in Ioi (0:ℝ), f y := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun _ hy => (h _ hy).le)) hf]
  have he : Function.support f ∩ Ioi 0 = Ioi 0 :=
    inter_eq_right.mpr fun y hy => (h y hy).ne'
  rw [he]
  simp

theorem x_pos (j : ℕ) : 0 < x j :=
  pos_integral (weight_int j) fun _ hy =>
    mul_pos (exp_pos _) (pow_pos (frac_bounds hy).1 j)

theorem gap_eq (i : ℕ) : gap i = ∫ y in Ioi (0:ℝ), exp (-y) * (y/(1+y))^i * (1/(1+y)) := by
  rw [gap,x,x,← integral_sub (weight_int i) (weight_int (i+1))]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have h : (0:ℝ) < 1+y := by linarith [mem_Ioi.mp hy]
  simp only [weight,pow_succ]
  field_simp
  ring

theorem gap_pos (i : ℕ) : 0 < gap i := by
  rw [gap,x,x,← integral_sub (weight_int i) (weight_int (i+1))]
  refine pos_integral ((weight_int i).sub (weight_int (i+1))) fun y hy => ?_
  have h := frac_bounds hy
  have hp : 0 < (y/(1+y))^i := pow_pos h.1 i
  simp only [weight,pow_succ]
  nlinarith [mul_pos (mul_pos (exp_pos (-y)) hp) (sub_pos.mpr h.2)]

theorem second_difference (j : ℕ) :
    ((j:ℝ)+1) * (x j - 2*x (j+1) + x (j+2)) = x (j+1) := by
  let g : ℝ → ℝ := fun y => ((j:ℝ)+1) * (weight j y - 2*weight (j+1) y + weight (j+2) y)
    - weight (j+1) y
  have i1 : IntegrableOn (fun y => weight j y - 2*weight (j+1) y) (Ioi 0) :=
    (weight_int j).sub ((weight_int (j+1)).const_mul 2)
  have i2 : IntegrableOn (fun y => weight j y - 2*weight (j+1) y + weight (j+2) y) (Ioi 0) :=
    i1.add (weight_int (j+2))
  have i3 : IntegrableOn (fun y => ((j:ℝ)+1) *
      (weight j y - 2*weight (j+1) y + weight (j+2) y)) (Ioi 0) := i2.const_mul _
  have hg : IntegrableOn g (Ioi 0) := i3.sub (weight_int (j+1))
  have hd (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : HasDerivAt (weight (j+1)) (g y) y := by
    have hy' : (1:ℝ)+y ≠ 0 := by linarith [mem_Ioi.mp hy]
    have h1 : HasDerivAt (fun y : ℝ => y/(1+y)) ((1*(1+y)-y*1)/(1+y)^2) y :=
      (hasDerivAt_id y).div ((hasDerivAt_id y).const_add 1) hy'
    have h2 : HasDerivAt (fun y : ℝ => exp (-y)) (-exp (-y)) y := by
      simpa using (hasDerivAt_neg y).exp
    have h := h2.mul (h1.pow (j+1))
    refine h.congr_deriv ?_
    simp only [g,weight,Nat.add_sub_cancel,pow_succ,Pi.pow_apply]
    push_cast
    field_simp
    ring
  have hc : ContinuousWithinAt (weight (j+1)) (Ici 0) 0 := by
    apply ContinuousAt.continuousWithinAt
    unfold weight
    fun_prop (disch := norm_num)
  have hl : Tendsto (weight (j+1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_exp_neg_atTop_nhds_zero)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    have h := frac_bounds hy
    have hp : 0 ≤ (y/(1+y))^(j+1) := pow_nonneg h.1.le _
    rw [weight,norm_of_nonneg (mul_nonneg (exp_pos _).le hp)]
    exact mul_le_of_le_one_right (exp_pos _).le (pow_le_one₀ h.1.le h.2.le)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hc hd hg hl
  have h0 : weight (j+1) 0 = 0 := by simp [weight]
  rw [h0,sub_zero] at h
  have he : ∫ y in Ioi (0:ℝ), g y =
      ((j:ℝ)+1) * (x j - 2*x (j+1) + x (j+2)) - x (j+1) := by
    unfold g x
    rw [integral_sub i3 (weight_int (j+1)),integral_const_mul,
      integral_add i1 (weight_int (j+2)),
      integral_sub (weight_int j) ((weight_int (j+1)).const_mul 2),integral_const_mul]
  linarith

/-- Telescoping form, x_j/j = D_j − D_{j+1}. -/
theorem gap_step (i : ℕ) : x (i+1) / ((i:ℝ)+1) = gap i - gap (i+1) := by
  rw [div_eq_iff (by positivity)]
  unfold gap
  linarith [second_difference i]

theorem gap_anti (i : ℕ) : gap (i+1) < gap i := by
  have h := gap_step i
  have hp : 0 < x (i+1) / ((i:ℝ)+1) := div_pos (x_pos _) (by positivity)
  linarith

theorem x_anti (i : ℕ) : x (i+1) < x i := by
  have h := gap_pos i
  unfold gap at h
  linarith

/-- Mass left before rank n+1. -/
def left (n : ℕ) : ℝ := 1 - ∑ j ∈ Finset.range n, x (j+1)

theorem left_zero : left 0 = 1 := by simp [left]

theorem left_succ (n : ℕ) : left (n+1) = left n - x (n+1) := by
  rw [left,left,Finset.sum_range_succ]
  ring

/-- The identity i D_i = 1 − X_i. -/
theorem left_gap (n : ℕ) : left (n+1) = ((n:ℝ)+1) * gap n := by
  induction n with
  | zero => rw [left_succ,left_zero,gap,x_zero];push_cast;ring
  | succ n ih =>
    have h := second_difference n
    rw [left_succ,ih]
    unfold gap
    push_cast
    linarith

theorem left_split (n : ℕ) : left n = x (n+1) + ((n:ℝ)+1) * gap n := by
  linarith [left_succ n,left_gap n]

theorem left_pos (n : ℕ) : 0 < left n := by
  rw [left_split]
  have := x_pos (n+1)
  have := gap_pos n
  positivity

/-- Optimal value per unit of squared remaining mass from rank n+1 on. -/
def rate (n : ℕ) : ℝ := gap n / (2*left n)

theorem rate_pos (n : ℕ) : 0 < rate n := div_pos (gap_pos n) (mul_pos two_pos (left_pos n))

theorem rate_small (n : ℕ) : 2*((n:ℝ)+1) * rate n < 1 := by
  have := left_pos n
  rw [rate,← mul_div_assoc,div_lt_one (by positivity),left_split]
  linarith [x_pos (n+1)]

theorem rate_step (n : ℕ) : rate n = step ((n:ℝ)+1) (rate (n+1)) := by
  have hr : rate (n+1) = gap (n+1) / (2*(((n:ℝ)+1) * gap n)) := by rw [rate,left_gap]
  have h1 := gap_pos n
  have h2 := gap_anti n
  have h3 := left_pos n
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hv : ((n:ℝ)+1) * rate (n+1) = gap (n+1) / (2*gap n) := by
    rw [hr]
    field_simp
  have hlt : gap (n+1) / (2*gap n) < 1/2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rw [step,if_neg (by rw [mul_assoc,hv];linarith),hv,rate]
  have hs : left n = ((n:ℝ)+1) * (2*gap n - gap (n+1)) := by
    have h := gap_step n
    rw [div_eq_iff hn.ne'] at h
    rw [left_split,h]
    ring
  have hq : 0 < 2*gap n - gap (n+1) := by linarith
  rw [hs]
  field_simp
  norm_num

theorem list_upper (xs : List ℝ) (n : ℕ) (z : ℝ) (hx : feasible z xs) :
    score 0 (n+1) z xs ≤ rate n * z^2 := by
  induction xs generalizing n z with
  | nil =>
    simp only [score,zero_mul]
    exact mul_nonneg (rate_pos n).le (sq_nonneg z)
  | cons a xs ih =>
    have hn : (0:ℝ) < ((n+1:ℕ):ℝ) := by positivity
    have htail : feasible (z-a) xs := by
      refine ⟨fun t ht => hx.1 t (by simp [ht]), ?_⟩
      have h := hx.2
      rw [List.sum_cons] at h
      linarith
    have h := step_upper (v:=rate (n+1)) hn ((List.sum_nonneg htail.1).trans htail.2)
      (sub_le_self z (hx.1 a (by simp)))
    rw [sub_sub_cancel] at h
    rw [score,rate_step]
    push_cast at h ⊢
    exact (add_le_add le_rfl (ih (n+1) (z-a) htail)).trans h

theorem back_rate (k n : ℕ) : backward (rate (k+n)) (k+1) n = rate k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [backward,show k+(n+1) = (k+1)+n by omega,ih (k+1),rate_step k]
    push_cast
    rfl

theorem back_change {e : ℝ} (he : 0 ≤ e) (n j : ℕ) (hj : 0 < j) :
    backward e j n ≤ backward 0 j n + e := by
  induction n generalizing j with
  | zero => simp [backward]
  | succ n ih => exact step_change (by exact_mod_cast hj) he (ih (j+1) (Nat.succ_pos j))

theorem rate_tendsto : Tendsto rate atTop (𝓝 0) := by
  refine squeeze_zero (fun n => (rate_pos n).le) (g:=fun n : ℕ => 1/((n:ℝ)+1)) (fun n => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [le_div_iff₀ (by positivity)]
  have hp : 0 < ((n:ℝ)+1) * rate n := mul_pos (by positivity) (rate_pos n)
  linarith [rate_small n]

theorem value_zero : V 0 = rate 0 := by
  apply le_antisymm
  · refine csSup_le ⟨_,contains 0 0⟩ ?_
    rintro _ ⟨xs,hx,rfl⟩
    simpa using list_upper xs 0 1 hx
  · have h (n : ℕ) (hn : 0 < n) : rate 0 ≤ V 0 + rate n := by
      have h1 := back_change (rate_pos n).le n 1 one_pos
      have h2 := back_rate 0 n
      rw [zero_add,zero_add] at h2
      rw [h2] at h1
      linarith [(zero_bracket n hn).1]
    refine ge_of_tendsto (x:=atTop) (f:=fun n => V 0 + rate n) ?_ ?_
    · simpa using rate_tendsto.const_add (V 0)
    · filter_upwards [eventually_gt_atTop 0] with n hn using h n hn

theorem rate_zero : rate 0 = gap 0 / 2 := by rw [rate,left_zero,mul_one]

/-- The constant C = V(0) equals half the integral of e^{-s}/(1+s). -/
theorem constant_integral : V 0 = 1/2 * ∫ s in Ioi (0:ℝ), exp (-s) / (1+s) := by
  rw [value_zero,rate_zero,gap_eq]
  simp only [pow_zero,mul_one,mul_one_div]
  ring

theorem gap_zero : gap 0 = 2 * V 0 := by rw [value_zero,rate_zero];ring

theorem x_one : x 1 = 1 - 2 * V 0 := by
  rw [← gap_zero,gap,x_zero]
  ring

#print axioms JointRanks.Stationary.second_difference
#print axioms JointRanks.Stationary.gap_step
#print axioms JointRanks.Stationary.left_gap
#print axioms JointRanks.Stationary.value_zero
#print axioms JointRanks.Stationary.constant_integral
end JointRanks.Stationary
