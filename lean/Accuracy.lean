import ValueExact
import Moments
import TableLimit

/-! How quickly the leading constant improves with the table order. The excess
V(1/(8c²)) − V(0) is asymptotic to πe·exp(−8c), and the order c needed for a relative
precision ε is (log(1/ε) + log(πe/(2C)))/8 + o(1). -/
noncomputable section
namespace JointRanks.Stationary
open Set Real Filter
open scoped Topology

/-- A recursion with a contraction of total weight infinity. -/
theorem settle {e : ℕ → ℝ} (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ α : ℝ, 1/((n:ℝ)+1) ≤ α ∧
    α ≤ 1 ∧ |e (n+1)| ≤ (1-α)*|e n|+α*δ) : Tendsto e atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h (ε/2) (by positivity))
  set M : ℝ := N*max (|e N|-ε/2) 0 with hM
  have hM0 : 0 ≤ M := by positivity
  have key (n : ℕ) (hn : N ≤ n) : (n:ℝ)*(|e n|-ε/2) ≤ M := by
    induction n, hn using Nat.le_induction with
    | base => exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
    | succ n hn ih =>
      obtain ⟨α,h1,h2,h3⟩ := hN n hn
      have hp : (0:ℝ) < (n:ℝ)+1 := by positivity
      rw [div_le_iff₀ hp] at h1
      have h4 : |e (n+1)|-ε/2 ≤ (1-α)*(|e n|-ε/2) := by linarith
      push_cast
      refine (mul_le_mul_of_nonneg_left h4 hp.le).trans ?_
      rcases le_total (|e n|-ε/2) 0 with h5 | h5
      · refine le_trans ?_ hM0
        exact mul_nonpos_of_nonneg_of_nonpos hp.le
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) h5)
      · refine le_trans ?_ ih
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) h5
  obtain ⟨K,hK⟩ := exists_nat_gt (M/(ε/2))
  refine ⟨max (max N K) 1,fun n hn => ?_⟩
  have h1 := key n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
  have h2 : (K:ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
  have h3 : (0:ℝ) < n := Nat.cast_pos.mpr ((le_max_right _ _).trans hn)
  rw [div_lt_iff₀ (by positivity)] at hK
  rw [Real.dist_eq,sub_zero]
  have h4 : (n:ℝ)*(|e n|-ε/2) < n*(ε/2) :=
    h1.trans_lt (hK.trans_le (mul_le_mul_of_nonneg_right h2 (by positivity)))
  linarith [lt_of_mul_lt_mul_left h4 h3.le]

theorem root_step : Tendsto (fun n : ℕ => √((n:ℝ)+1)-√(n:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1/√(n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop root_atTop
  refine squeeze_zero' (.of_forall fun n => sub_nonneg.mpr (sqrt_le_sqrt (by linarith))) ?_ h
  filter_upwards [root_atTop.eventually_gt_atTop 0] with n hn
  rw [le_div_iff₀ hn]
  have h1 := sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have h2 := sq_sqrt (show (0:ℝ) ≤ (n:ℝ)+1 by positivity)
  have h3 : √(n:ℝ) ≤ √((n:ℝ)+1) := sqrt_le_sqrt (by linarith)
  nlinarith

theorem cast_ratio : Tendsto (fun n : ℕ => √√((n:ℝ)/((n:ℝ)+1))) atTop (𝓝 1) := by
  have h := ((continuous_sqrt.comp continuous_sqrt).tendsto (1:ℝ)).comp
    (tendsto_natCast_div_add_atTop (1:ℝ))
  simpa [Function.comp_def] using h

/-- The list entry relative to the next difference. -/
def share (n : ℕ) : ℝ := x (n+1)/(√((n:ℝ)+1)*gap n)

theorem list_next : Tendsto (fun n : ℕ => exp (2*√((n:ℝ)+1)-1)/√√((n:ℝ)+1)*x (n+1)) atTop
    (𝓝 peak) := by
  have h := list_limit.comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using h

theorem share_limit : Tendsto share atTop (𝓝 1) := by
  have h1 := (list_next.div gap_limit peak_pos.ne').mul
    (((continuous_exp.tendsto _).comp (root_step.const_mul (-2))).mul cast_ratio)
  simp only [mul_zero,exp_zero,mul_one,div_self peak_pos.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [root_atTop.eventually_gt_atTop 0] with n hn
  have hg := gap_pos n
  have hn' : 0 < √((n:ℝ)+1) := by positivity
  have h2 : 0 < √√(n:ℝ) := sqrt_pos.mpr hn
  have h3 : 0 < √√((n:ℝ)+1) := sqrt_pos.mpr hn'
  have h4 : √√((n:ℝ)/((n:ℝ)+1)) = √√(n:ℝ)/√√((n:ℝ)+1) := by
    rw [sqrt_div (Nat.cast_nonneg n),sqrt_div (sqrt_nonneg _)]
  have h5 : exp (2*√((n:ℝ)+1)-1) = exp (2*√(n:ℝ)-1)*exp (2*(√((n:ℝ)+1)-√(n:ℝ))) := by
    rw [← exp_add]; congr 1; ring
  have h6 : exp (-2*(√((n:ℝ)+1)-√(n:ℝ))) = (exp (2*(√((n:ℝ)+1)-√(n:ℝ))))⁻¹ := by
    rw [← exp_neg]; congr 1; ring
  simp only [Function.comp_apply,Pi.div_apply,share]
  rw [h4,h5,h6]
  have h7 : √√((n:ℝ)+1)*√√((n:ℝ)+1) = √((n:ℝ)+1) := mul_self_sqrt hn'.le
  generalize √√((n:ℝ)+1) = r at *
  rw [← h7]
  field_simp

/-- The product of the denominator and the difference, times √(n+1). -/
def paired (n : ℕ) : ℝ := √((n:ℝ)+1)*(denom n*gap n)

theorem gap_shrink (n : ℕ) : gap (n+1) = (1-share n/√((n:ℝ)+1))*gap n := by
  have h := gap_step n
  have hg := gap_pos n
  have hn : 0 < √((n:ℝ)+1) := by positivity
  have hs : √((n:ℝ)+1)*√((n:ℝ)+1) = (n:ℝ)+1 := mul_self_sqrt (by positivity)
  have h2 : share n/√((n:ℝ)+1)*gap n = x (n+1)/((n:ℝ)+1) := by
    unfold share
    generalize √((n:ℝ)+1) = s at *
    rw [← hs]; field_simp
  linarith

theorem paired_step (n : ℕ) : paired (n+1) =
    √((n:ℝ)+2)/√((n:ℝ)+1)*(1-share n/√((n:ℝ)+1))*
      (1/√((n:ℝ)+1)+(1-share n/√((n:ℝ)+1))*paired n) := by
  have h1 := casorati n
  have h2 := gap_shrink n
  have hn : 0 < √((n:ℝ)+1) := by positivity
  have hs : √((n:ℝ)+1)*√((n:ℝ)+1) = (n:ℝ)+1 := mul_self_sqrt (by positivity)
  unfold paired
  rw [h2] at h1 ⊢
  push_cast
  rw [show (n:ℝ)+1+1 = n+2 by ring]
  generalize 1-share n/√((n:ℝ)+1) = ρ at *
  have h3 : denom (n+1)*gap n = 1/((n:ℝ)+1)+denom n*(ρ*gap n) := by linarith
  generalize √((n:ℝ)+1) = s at *
  rw [show denom (n+1)*(ρ*gap n) = ρ*(denom (n+1)*gap n) by ring,h3,← hs]
  field_simp

theorem paired_limit : Tendsto paired atTop (𝓝 (1/2)) := by
  have hroot : Tendsto (fun n : ℕ => √((n:ℝ)+1)) atTop atTop := by
    have h := root_atTop.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def] using h
  have hh : Tendsto (fun n : ℕ => share n/√((n:ℝ)+1)) atTop (𝓝 0) := share_limit.div_atTop hroot
  have hρ : Tendsto (fun n : ℕ => 1-share n/√((n:ℝ)+1)) atTop (𝓝 1) := by
    simpa using hh.const_sub 1
  have hstep : Tendsto (fun n : ℕ => √((n:ℝ)+2)-√((n:ℝ)+1)) atTop (𝓝 0) := by
    have h := root_step.comp (tendsto_add_atTop_nat 1)
    refine h.congr fun n => ?_
    simp only [Function.comp_apply]
    push_cast
    rw [show (n:ℝ)+1+1 = n+2 by ring]
  have hσ : Tendsto (fun n : ℕ => √((n:ℝ)+2)/√((n:ℝ)+1)) atTop (𝓝 1) := by
    have h := (hstep.div_atTop hroot).const_add 1
    rw [add_zero] at h
    refine h.congr fun n => ?_
    have hn : 0 < √((n:ℝ)+1) := by positivity
    field_simp; ring
  have ha : Tendsto (fun n : ℕ => share n*(2-share n/√((n:ℝ)+1))-
      (√((n:ℝ)+2)-√((n:ℝ)+1))*(1-share n/√((n:ℝ)+1))^2) atTop (𝓝 2) := by
    have h := (share_limit.mul (hh.const_sub 2)).sub (hstep.mul (hρ.pow 2))
    simpa using h
  have hb : Tendsto (fun n : ℕ => √((n:ℝ)+2)/√((n:ℝ)+1)*(1-share n/√((n:ℝ)+1))-
      (share n*(2-share n/√((n:ℝ)+1))-
      (√((n:ℝ)+2)-√((n:ℝ)+1))*(1-share n/√((n:ℝ)+1))^2)/2) atTop (𝓝 0) := by
    have h := (hσ.mul hρ).sub (ha.div_const 2)
    simpa using h
  have h0 : Tendsto (fun n => paired n-1/2) atTop (𝓝 0) := by
    refine settle fun δ hδ => ?_
    filter_upwards [ha.eventually_const_lt (show (1:ℝ) < 2 by norm_num),
      hb.abs.eventually_lt_const (show |(0:ℝ)| < δ by simpa using hδ)] with n h1 h2
    have hn : 0 < √((n:ℝ)+1) := by positivity
    have hn2 : 0 < √((n:ℝ)+2) := by positivity
    have hs : √((n:ℝ)+1)*√((n:ℝ)+1) = (n:ℝ)+1 := mul_self_sqrt (by positivity)
    have hn1 : 1 ≤ √((n:ℝ)+1) := one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hc : √((n:ℝ)+2)/√((n:ℝ)+1)*(1-share n/√((n:ℝ)+1))^2 =
        1-(share n*(2-share n/√((n:ℝ)+1))-
      (√((n:ℝ)+2)-√((n:ℝ)+1))*(1-share n/√((n:ℝ)+1))^2)/√((n:ℝ)+1) := by
      field_simp; ring
    have hp := paired_step n
    have hc0 : 0 ≤ √((n:ℝ)+2)/√((n:ℝ)+1)*(1-share n/√((n:ℝ)+1))^2 := by positivity
    set a := share n*(2-share n/√((n:ℝ)+1))-
      (√((n:ℝ)+2)-√((n:ℝ)+1))*(1-share n/√((n:ℝ)+1))^2 with ha'
    set β := √((n:ℝ)+2)/√((n:ℝ)+1)*(1-share n/√((n:ℝ)+1)) with hβ
    rw [hc] at hc0
    refine ⟨a/√((n:ℝ)+1),?_,by linarith,?_⟩
    · have h4 : 1/((n:ℝ)+1) ≤ 1/√((n:ℝ)+1) :=
        one_div_le_one_div_of_le hn (by nlinarith)
      exact h4.trans (div_le_div_of_nonneg_right h1.le hn.le)
    · have h3 : paired (n+1)-1/2 = (1-a/√((n:ℝ)+1))*(paired n-1/2)+(β-a/2)/√((n:ℝ)+1) := by
        have h4 : β*(1-share n/√((n:ℝ)+1)) = 1-a/√((n:ℝ)+1) := by rw [← hc,hβ]; ring
        rw [hp]
        linear_combination (paired n)*h4
      rw [h3]
      refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul,abs_of_nonneg hc0]) ?_)
      rw [abs_div,abs_of_pos hn,div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (h2.le.trans (by nlinarith)) hn.le
  have h := h0.add_const (1/2)
  rw [zero_add] at h
  exact h.congr fun n => by ring

/-- Along r = n+1 the excess is asymptotic to πe·exp(−4√r). -/
theorem excess_limit : Tendsto (fun n : ℕ =>
    (V (1/(2*((n:ℝ)+1)))-V 0)*exp (4*√((n:ℝ)+1))) atTop (𝓝 (π*exp 1)) := by
  have hp : Tendsto (fun n : ℕ => denom n*x (n+1)) atTop (𝓝 (1/2)) := by
    have h := share_limit.mul paired_limit
    rw [one_mul] at h
    refine h.congr fun n => ?_
    have hn : 0 < √((n:ℝ)+1) := by positivity
    have hg := gap_pos n
    unfold share paired
    field_simp
  have h1 := ((list_next.mul gap_limit).div cast_ratio one_ne_zero).mul
    ((continuous_exp.tendsto _).comp ((root_step.const_mul 2).const_add 2))
  have h2 := h1.div ((hp.const_sub 1).const_mul 2) (by norm_num)
  have he : peak*peak/1*exp (2+2*0)/(2*(1-1/2)) = π*exp 1 := by
    have h3 : √π*√π = π := mul_self_sqrt pi_pos.le
    have h4 : exp (-1/2)*exp (-1/2)*exp 2 = exp 1 := by
      rw [← exp_add,← exp_add]; norm_num
    unfold peak
    rw [mul_zero,add_zero]
    linear_combination (exp (-1/2)*exp (-1/2)*exp 2)*h3+π*h4
  rw [he] at h2
  refine h2.congr' ?_
  filter_upwards [root_atTop.eventually_gt_atTop 0,
    hp.eventually_lt_const (show (1/2:ℝ) < 1 by norm_num)] with n hn hlt
  have h3 := excess_exact n
  have hn' : 0 < √((n:ℝ)+1) := by positivity
  have hr : 0 < √√(n:ℝ) := sqrt_pos.mpr hn
  have hr' : 0 < √√((n:ℝ)+1) := sqrt_pos.mpr hn'
  have h4 : √√((n:ℝ)/((n:ℝ)+1)) = √√(n:ℝ)/√√((n:ℝ)+1) := by
    rw [sqrt_div (Nat.cast_nonneg n),sqrt_div (sqrt_nonneg _)]
  have h5 : exp (4*√((n:ℝ)+1)) = exp (2*√((n:ℝ)+1)-1)*exp (2*√(n:ℝ)-1)*
      exp (2+2*(√((n:ℝ)+1)-√(n:ℝ))) := by
    rw [← exp_add,← exp_add]; congr 1; ring
  have h6 : 0 < 1-denom n*x (n+1) := by linarith
  simp only [Function.comp_apply,Pi.div_apply]
  rw [div_eq_iff (by positivity),h4,h5]
  rw [show ∀ a b c d e : ℝ, (a-b)*(c*d*e)*(2*(1-denom n*x (n+1))) =
    ((a-b)*(2*(1-denom n*x (n+1))))*(c*d*e) by intros; ring,h3]
  field_simp

theorem root_near {c y : ℝ} (hc : 0 < c) (hy : 0 ≤ y) (h : |4*c^2-y| ≤ 1) :
    |8*c-4*√y| ≤ 2/c := by
  have h1 : (2*c-√y)*(2*c+√y) = 4*c^2-y := by linear_combination -(sq_sqrt hy)
  have h2 : 0 ≤ √y := sqrt_nonneg y
  rw [← h1,abs_mul,abs_of_pos (show 0 < 2*c+√y by linarith)] at h
  rw [show 8*c-4*√y = 4*(2*c-√y) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),
    le_div_iff₀ hc]
  nlinarith [abs_nonneg (2*c-√y)]

/-- The first statement of the proposition. -/
theorem accuracy_curve : Tendsto (fun c : ℝ => (V (1/(8*c^2))-V 0)*exp (8*c)) atTop
    (𝓝 (π*exp 1)) := by
  have hsq : Tendsto (fun c : ℝ => 4*c^2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)
  have hr : Tendsto (fun c : ℝ => ⌊4*c^2⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hsq
  have hr1 : Tendsto (fun c : ℝ => ⌊4*c^2⌋₊-1) atTop atTop := (tendsto_sub_atTop_nat 1).comp hr
  have hinv : Tendsto (fun c : ℝ => 2/c) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlow : Tendsto (fun c : ℝ => 8*c-4*√((⌊4*c^2⌋₊:ℝ)+1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_gt_atTop 0] with c hc
    refine root_near hc (by positivity) ?_
    have h1 := Nat.lt_floor_add_one (4*c^2)
    have h2 := Nat.floor_le (show 0 ≤ 4*c^2 by positivity)
    rw [abs_le]; constructor <;> linarith
  have hupp : Tendsto (fun c : ℝ => 8*c-4*√(⌊4*c^2⌋₊:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hinv
    filter_upwards [eventually_gt_atTop 0] with c hc
    refine root_near hc (by positivity) ?_
    have h1 := Nat.lt_floor_add_one (4*c^2)
    have h2 := Nat.floor_le (show 0 ≤ 4*c^2 by positivity)
    rw [abs_le]; constructor <;> linarith
  have l1 := (excess_limit.comp hr).mul ((continuous_exp.tendsto _).comp hlow)
  have l2 := (excess_limit.comp hr1).mul ((continuous_exp.tendsto _).comp hupp)
  rw [exp_zero,mul_one] at l1 l2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l1 l2 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc
    have h1 := Nat.lt_floor_add_one (4*c^2)
    simp only [Function.comp_apply]
    rw [mul_assoc,← exp_add,show 4*√((⌊4*c^2⌋₊:ℝ)+1)+(8*c-4*√((⌊4*c^2⌋₊:ℝ)+1)) = 8*c by ring]
    refine mul_le_mul_of_nonneg_right (sub_le_sub_right (value_mono ?_) _) (exp_pos _).le
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  · filter_upwards [eventually_ge_atTop 1] with c hc
    have hc0 : 0 < c := by linarith
    have h2 := Nat.floor_le (show 0 ≤ 4*c^2 by positivity)
    have h3 : 1 ≤ ⌊4*c^2⌋₊ := Nat.le_floor (by push_cast; nlinarith)
    have h4 : (((⌊4*c^2⌋₊-1:ℕ):ℝ)+1) = ⌊4*c^2⌋₊ := by rw [Nat.cast_sub h3]; push_cast; ring
    have h5 : (0:ℝ) < ⌊4*c^2⌋₊ := Nat.cast_pos.mpr h3
    simp only [Function.comp_apply]
    rw [h4,mul_assoc,← exp_add,show 4*√(⌊4*c^2⌋₊:ℝ)+(8*c-4*√(⌊4*c^2⌋₊:ℝ)) = 8*c by ring]
    refine mul_le_mul_of_nonneg_right (sub_le_sub_right (value_mono ?_) _) (exp_pos _).le
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- The first statement as a ratio. -/
theorem accuracy_ratio : Tendsto (fun c : ℝ => (V (1/(8*c^2))-V 0)/(π*exp 1*exp (-(8*c)))) atTop
    (𝓝 1) := by
  have h := accuracy_curve.div_const (π*exp 1)
  have hp : π*exp 1 ≠ 0 := (mul_pos pi_pos (exp_pos 1)).ne'
  rw [div_self hp] at h
  refine h.congr fun c => ?_
  rw [exp_neg]
  field_simp

/-- V is strictly increasing on the nonnegative numbers. -/
theorem value_lt {L M : ℝ} (h0 : 0 ≤ L) (h : L < M) : V L < V M := by
  have hM : 0 < M := h0.trans_lt h
  have h1 := Degree.value_chord (t:=L/M) (L:=M) (by positivity) ((div_le_one hM).mpr h.le)
  rw [div_mul_cancel₀ _ hM.ne'] at h1
  have h2 := Degree.value_positive hM
  have h3 : 0 < 1-L/M := sub_pos.mpr ((div_lt_one hM).mpr h)
  nlinarith [mul_pos h3 (sub_pos.mpr h2)]

/-- The order needed for a relative precision ε exists and is unique. -/
theorem level_unique {ε : ℝ} (hε : 0 < ε) :
    ∃! c : ℝ, 0 < c ∧ V (1/(8*c^2)) = V 0*(1+ε)^2 := by
  have h0 : 0 < V 0 := by linarith [value_low]
  have h1 : V 0 < V 0*(1+ε)^2 := by nlinarith [mul_pos h0 hε,mul_pos h0 (pow_pos hε 2)]
  obtain ⟨L,⟨hL0,_⟩,hL⟩ := intermediate_value_Icc (f:=V) (a:=0) (b:=V 0*(1+ε)^2) (by positivity)
    Degree.value_continuous.continuousOn ⟨h1.le,value_ge _⟩
  have hL1 : 0 < L := by
    rcases hL0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hL; exact absurd hL h1.ne
  refine ⟨√(1/(8*L)),⟨by positivity,?_⟩,?_⟩
  · rw [sq_sqrt (by positivity),← hL]
    congr 1; field_simp
  · rintro c ⟨hc,he⟩
    have h2 : 1/(8*c^2) = L := by
      rcases lt_trichotomy (1/(8*c^2)) L with h | h | h
      · have := value_lt (by positivity) h; linarith
      · exact h
      · have := value_lt hL0 h; linarith
    rw [← h2,show 1/(8*(1/(8*c^2))) = c^2 by field_simp,sqrt_sq hc.le]

/-- The number c_ε. -/
def level (ε : ℝ) : ℝ := if h : 0 < ε then (level_unique h).choose else 1

theorem level_spec {ε : ℝ} (hε : 0 < ε) :
    0 < level ε ∧ V (1/(8*(level ε)^2)) = V 0*(1+ε)^2 := by
  unfold level
  rw [dif_pos hε]
  exact (level_unique hε).choose_spec.1

theorem level_atTop : Tendsto level (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun M => ?_
  have hM : (0:ℝ) < max M 1 := lt_max_of_lt_right one_pos
  have h1 : V 0 < V (1/(8*(max M 1)^2)) := value_lt le_rfl (by positivity)
  have h2 : Tendsto (fun ε : ℝ => V 0*(1+ε)^2) (𝓝[>] 0) (𝓝 (V 0)) := by
    have h : ContinuousAt (fun ε : ℝ => V 0*(1+ε)^2) 0 := by fun_prop
    have h3 := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa using h3
  filter_upwards [h2.eventually_lt_const h1,self_mem_nhdsWithin] with ε h3 hε
  obtain ⟨h4,h5⟩ := level_spec hε
  by_contra hlt
  have h6 : level ε ≤ max M 1 := (not_le.mp hlt).le.trans (le_max_left _ _)
  have h7 : V (1/(8*(max M 1)^2)) ≤ V (1/(8*(level ε)^2)) :=
    value_mono (one_div_le_one_div_of_le (by positivity) (by gcongr))
  linarith

/-- The second statement of the proposition. -/
theorem level_limit : Tendsto (fun ε : ℝ =>
    level ε-1/8*(log (1/ε)+log (π*exp 1/(2*V 0)))) (𝓝[>] 0) (𝓝 0) := by
  have h0 : 0 < V 0 := by linarith [value_low]
  have hp : 0 < π*exp 1 := mul_pos pi_pos (exp_pos 1)
  have h1 := (accuracy_curve.comp level_atTop).log hp.ne'
  have h2 : Tendsto (fun ε : ℝ => log (2+ε)) (𝓝[>] 0) (𝓝 (log 2)) := by
    have h : ContinuousAt (fun ε : ℝ => log (2+ε)) 0 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    have h3 := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    simpa using h3
  have h3 := ((h1.sub h2).sub_const (log (π*exp 1)-log 2)).const_mul (1/8)
  rw [sub_self,mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  obtain ⟨_,h5⟩ := level_spec hε
  simp only [Function.comp_apply]
  rw [h5,show V 0*(1+ε)^2-V 0 = V 0*ε*(2+ε) by ring,log_mul (by positivity) (exp_pos _).ne',
    log_mul (by positivity) (by positivity),log_mul h0.ne' hε'.ne',log_exp,
    log_div hp.ne' (by positivity),log_mul two_ne_zero h0.ne',one_div ε,log_inv]
  ring

#print axioms JointRanks.Stationary.accuracy_ratio
#print axioms JointRanks.Stationary.level_unique
#print axioms JointRanks.Stationary.level_limit
end JointRanks.Stationary
