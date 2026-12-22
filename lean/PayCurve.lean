import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The curve that turns two charges of a name into its payment. It is a constant plus an
exponential, so a product of independent factors estimates it without bias. -/
noncomputable section
namespace JointRanks.Curve
open Finset Real

theorem bend_exists : ∃ a : ℝ, 31/20 ≤ a ∧ a ≤ 8/5 ∧ 2*exp (-a) = 2-a := by
  have hc : ContinuousOn (fun a : ℝ => 2-a-2*exp (-a)) (Set.Icc (31/20) (8/5)) := by fun_prop
  have h1 : (fun a : ℝ => 2-a-2*exp (-a)) (8/5) ≤ 0 := by
    have h2 : exp (8/5:ℝ) ≤ 5 := by
      have h3 : exp (8/5:ℝ)^5 = exp 1^8 := by
        rw [← exp_nat_mul,← exp_nat_mul]; norm_num
      have h4 : exp 1^8 ≤ (2.7182818286:ℝ)^8 :=
        pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 8
      refine le_of_pow_le_pow_left₀ (n:=5) (by norm_num) (by norm_num) ?_
      rw [h3]
      exact h4.trans (by norm_num)
    have h3 : (1:ℝ)/5 ≤ exp (-(8/5)) := by
      rw [exp_neg,← one_div]; exact one_div_le_one_div_of_le (exp_pos _) h2
    dsimp only
    linarith
  have h2 : 0 ≤ (fun a : ℝ => 2-a-2*exp (-a)) (31/20) := by
    have h3 := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 31/20 by norm_num) 5
    have h4 : (40:ℝ)/9 ≤ exp (31/20) := by
      refine le_trans ?_ h3
      norm_num [sum_range_succ,Nat.factorial]
    have h5 : exp (-(31/20:ℝ)) ≤ 9/40 := by
      rw [exp_neg,← one_div,show (9:ℝ)/40 = 1/(40/9) by norm_num]
      exact one_div_le_one_div_of_le (by norm_num) h4
    dsimp only
    linarith
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc' (by norm_num) hc ⟨h1,h2⟩
  exact ⟨a,ha.1,ha.2,by dsimp only at h; linarith⟩

/-- The exponent of the curve. -/
def bend : ℝ := bend_exists.choose
theorem bend_low : 31/20 ≤ bend := bend_exists.choose_spec.1
theorem bend_high : bend ≤ 8/5 := bend_exists.choose_spec.2.1
theorem bend_eq : 2*exp (-bend) = 2-bend := bend_exists.choose_spec.2.2
theorem bend_pos : 0 < bend := by linarith [bend_low]

/-- The payment per unit of the smaller charge, for the ratio b of the two charges. -/
def pay (b : ℝ) : ℝ := 1-1/bend+exp (bend*(b-1))/bend

theorem pay_mono {b c : ℝ} (h : b ≤ c) : pay b ≤ pay c := by
  have := bend_pos
  unfold pay
  gcongr

theorem pay_zero : pay 0 = 1/2 := by
  have h := bend_pos
  have h1 := bend_eq
  unfold pay
  rw [zero_sub,mul_neg_one]
  field_simp
  linarith

theorem pay_ge (b : ℝ) : b ≤ pay b := by
  have h := bend_pos
  have h1 := add_one_le_exp (bend*(b-1))
  have h2 : (bend*(b-1)+1)/bend ≤ exp (bend*(b-1))/bend := by gcongr
  have h3 : (bend*(b-1)+1)/bend = b-1+1/bend := by field_simp
  unfold pay
  linarith

theorem pay_half {b : ℝ} (h : 0 ≤ b) : 1/2 ≤ pay b := pay_zero ▸ pay_mono h

theorem pay_low (b : ℝ) : 1/3 ≤ pay b := by
  have h := bend_pos
  have h1 : 1/bend ≤ 2/3 := by rw [div_le_iff₀ h]; linarith [bend_low]
  have h2 : 0 ≤ exp (bend*(b-1))/bend := by positivity
  unfold pay
  linarith

theorem pay_two : pay 2 ≤ 5 := by
  have h := bend_pos
  have h1 : exp bend ≤ 5 := by
    have h2 : exp (-bend) = 1-bend/2 := by linarith [bend_eq]
    have h3 : (1:ℝ)/5 ≤ exp (-bend) := by rw [h2]; linarith [bend_high]
    rw [exp_neg,← one_div] at h3
    exact (one_div_le_one_div (by norm_num) (exp_pos _)).mp h3
  have h2 : exp (bend*(2-1))/bend ≤ 4 := by
    rw [div_le_iff₀ h]
    norm_num
    linarith [bend_low]
  have h3 : 0 < 1/bend := by positivity
  unfold pay
  linarith

theorem pay_neg {b : ℝ} (h : b ≤ 0) : 1/2+b ≤ pay b := by
  have h0 := bend_pos
  have h1 := add_one_le_exp (bend*b)
  have h2 : exp (bend*(b-1)) = exp (-bend)*exp (bend*b) := by rw [← exp_add]; congr 1; ring
  have h3 : exp (-bend)*(bend*b+1) ≤ exp (bend*(b-1)) := by
    rw [h2]; exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  have h4 : exp (-bend) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h5 : exp (-bend)*(bend*b+1)/bend ≤ exp (bend*(b-1))/bend := by gcongr
  have h6 : exp (-bend)*(bend*b+1)/bend = exp (-bend)*b+exp (-bend)/bend := by field_simp
  have h7 := pay_zero
  unfold pay at h7 ⊢
  rw [zero_sub,mul_neg_one] at h7
  nlinarith

/-- The key inequality in terms of y = 1-b. -/
theorem bend_chord {y : ℝ} (_h0 : -1 < y) (h1 : y ≤ 1) :
    (1+y)*exp (-(bend*y)) ≤ 1-(bend-1)*y := by
  have ha := bend_low
  have hb := bend_high
  have hd (y : ℝ) : HasDerivAt (fun y => 1-(bend-1)*y-(1+y)*exp (-(bend*y)))
      (-(bend-1)+(bend-1+bend*y)*exp (-(bend*y))) y := by
    have e1 : HasDerivAt (fun y : ℝ => exp (-(bend*y))) (exp (-(bend*y))*(-(bend*1))) y :=
      (((hasDerivAt_id y).const_mul bend).neg).exp
    have e2 := ((hasDerivAt_id y).const_add 1).mul e1
    have e3 := (((hasDerivAt_id y).const_mul (bend-1)).const_sub 1).sub e2
    refine e3.congr_deriv ?_
    simp only [id]
    ring
  rcases le_or_gt y 0 with hy | hy
  · have hanti : AntitoneOn (fun y => 1-(bend-1)*y-(1+y)*exp (-(bend*y))) (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Iic] at hx
      have hx : x < 0 := hx
      rw [(hd x).deriv,exp_neg,← div_eq_mul_inv]
      have h2 := add_one_le_exp (bend*x)
      have h3 : (bend-1+bend*x)/exp (bend*x) ≤ bend-1 := by
        rw [div_le_iff₀ (exp_pos _)]
        nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ bend-1 by linarith),
          mul_nonneg (mul_nonneg (show 0 ≤ bend by linarith) (neg_nonneg.mpr hx.le))
            (show 0 ≤ 2-bend by linarith)]
      linarith
    have h2 := hanti (show y ∈ Set.Iic 0 from hy) (Set.mem_Iic.mpr le_rfl) hy
    simp only [mul_zero,neg_zero,exp_zero,sub_zero,add_zero,mul_one,sub_self] at h2
    linarith
  have hsmall : ∀ y : ℝ, 0 ≤ y → y ≤ 3/10 → (1+y)*exp (-(bend*y)) ≤ 1-(bend-1)*y := by
    intro y hy h3
    have h2 := quadratic_le_exp_of_nonneg (show 0 ≤ bend*y by positivity)
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have h4 : 0 ≤ 1-(bend-1)*y := by nlinarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 h4)
    have h5 : 0 ≤ 1-bend/2-bend*(bend-1)*y/2 := by nlinarith
    have h6 := mul_nonneg (mul_nonneg (show 0 ≤ bend by linarith) (sq_nonneg y)) h5
    nlinarith
  rcases le_or_gt y (3/10) with h3 | h3
  · exact hsmall y hy.le h3
  have hd2 (y : ℝ) : HasDerivAt (fun y => -(bend-1)+(bend-1+bend*y)*exp (-(bend*y)))
      (bend*(2-bend-bend*y)*exp (-(bend*y))) y := by
    have e1 : HasDerivAt (fun y : ℝ => exp (-(bend*y))) (exp (-(bend*y))*(-(bend*1))) y :=
      (((hasDerivAt_id y).const_mul bend).neg).exp
    have e2 := ((((hasDerivAt_id y).const_mul bend).const_add (bend-1)).mul e1).const_add (-(bend-1))
    refine e2.congr_deriv ?_
    simp only [id]
    ring
  have hconc : ConcaveOn ℝ (Set.Icc (3/10) 1) (fun y => 1-(bend-1)*y-(1+y)*exp (-(bend*y))) := by
    refine concaveOn_of_deriv2_nonpos (convex_Icc _ _)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_ fun x hx => ?_
    · rw [funext fun x => (hd x).deriv]
      exact fun x _ => (hd2 x).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      rw [Function.iterate_succ,Function.iterate_one,Function.comp_apply,
        funext fun x => (hd x).deriv,(hd2 x).deriv]
      refine mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_)
        (exp_pos _).le
      nlinarith [hx.1]
  have h4 := hconc.min_le_of_mem_Icc (x:=3/10) (y:=1) (z:=y) ⟨le_rfl,by norm_num⟩
    ⟨by norm_num,le_rfl⟩ ⟨h3.le,h1⟩
  have h5 := hsmall (3/10) (by norm_num) le_rfl
  have h6 : (1+(1:ℝ))*exp (-(bend*1)) = 2-bend := by rw [mul_one]; linarith [bend_eq]
  have h7 := le_min (show (0:ℝ) ≤ 1-(bend-1)*(3/10)-(1+3/10)*exp (-(bend*(3/10))) by linarith)
    (show (0:ℝ) ≤ 1-(bend-1)*1-(1+1)*exp (-(bend*1)) by rw [h6]; linarith)
  have h8 := h7.trans h4
  linarith

theorem pay_inv {b : ℝ} (h0 : 0 ≤ b) (h2 : b < 2) : pay b*(2-b) ≤ 1 := by
  have h := bend_pos
  have h1 := bend_chord (y:=1-b) (by linarith) (by linarith)
  have e : -(bend*(1-b)) = bend*(b-1) := by ring
  rw [e] at h1
  unfold pay
  have h3 : (1-1/bend+exp (bend*(b-1))/bend)*(2-b) =
      (2-b)-(2-b)/bend+(1+(1-b))*exp (bend*(b-1))/bend := by ring
  rw [h3]
  have h4 : (1+(1-b))*exp (bend*(b-1))/bend ≤ (1-(bend-1)*(1-b))/bend := by gcongr
  have h5 : (2-b)-(2-b)/bend+(1-(bend-1)*(1-b))/bend = 1 := by field_simp; ring
  linarith

/-- Payment for an estimate r of the smaller charge, with s twice this charge minus the larger one. -/
def amount (r s : ℝ) : ℝ := r*pay (2-s/r)

theorem amount_zero (s : ℝ) : amount 0 s = 0 := zero_mul _

theorem amount_low {r : ℝ} (hr : 0 ≤ r) (s : ℝ) : r/3 ≤ amount r s := by
  have := mul_le_mul_of_nonneg_left (pay_low (2-s/r)) hr
  unfold amount; linarith

theorem amount_mono {r r' s : ℝ} (hr : 0 ≤ r) (h : r ≤ r') (hs : 0 ≤ s) :
    amount r s ≤ amount r' s := by
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0,amount_zero]
    have := amount_low (hr.trans h) s
    linarith [hr.trans h]
  · refine mul_le_mul h (pay_mono ?_) (by linarith [pay_low (2-s/r)]) (hr.trans h)
    have : s/r' ≤ s/r := div_le_div_of_nonneg_left hs h0 h
    linarith

theorem amount_add {r t s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    amount (r+t) s ≤ amount r s+5*t := by
  have hb := bend_pos
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0,amount_zero,zero_add,zero_add]
    have h1 : pay (2-s/t) ≤ 5 := (pay_mono (by have : 0 ≤ s/t := by positivity
                                               linarith)).trans pay_two
    have := mul_le_mul_of_nonneg_left h1 ht
    unfold amount; linarith
  have h1 : 0 < r+t := by linarith
  have h2 := convexOn_exp.2 (Set.mem_univ (bend*(2-s/r-1))) (Set.mem_univ (bend*(2-1)))
    (show 0 ≤ r/(r+t) by positivity) (show 0 ≤ t/(r+t) by positivity) (by field_simp)
  simp only [smul_eq_mul] at h2
  have h3 : r/(r+t)*(bend*(2-s/r-1))+t/(r+t)*(bend*(2-1)) = bend*(2-s/(r+t)-1) := by
    field_simp; ring
  rw [h3] at h2
  have h4 : amount (r+t) s ≤ amount r s+t*pay 2 := by
    unfold amount pay
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (r+t)/bend by positivity)
    have h6 : (r+t)/bend*(r/(r+t)*exp (bend*(2-s/r-1))+t/(r+t)*exp (bend*(2-1))) =
        r*(exp (bend*(2-s/r-1))/bend)+t*(exp (bend*(2-1))/bend) := by field_simp
    rw [h6] at h5
    have h7 : (r+t)/bend*exp (bend*(2-s/(r+t)-1)) = (r+t)*(exp (bend*(2-s/(r+t)-1))/bend) := by ring
    rw [h7] at h5
    linarith
  linarith [mul_le_mul_of_nonneg_left pay_two ht]

variable {r M C s B : ℝ}

/-- An estimate below the charge costs no more than the budget. -/
theorem amount_under (hr : 0 ≤ r) (hrM : r ≤ M) (hs : 0 ≤ s) (hs2 : s ≤ 2*M) (hC : 0 ≤ C)
    (h : M^2 ≤ C*s) : amount r s-r/2 ≤ C-M/2 := by
  have hM : 0 ≤ M := hr.trans hrM
  have hMC : M/2 ≤ C := by
    rcases hM.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using hC
    · have h1 : M*M ≤ 2*C*M := by nlinarith
      have := le_of_mul_le_mul_right h1 h0
      linarith
  rcases hr.eq_or_lt with h0 | h0
  · rw [← h0,amount_zero]; linarith
  rcases le_or_gt (2*r) s with h1 | h1
  · have h2 : pay (2-s/r) ≤ 1/2 := by
      rw [← pay_zero]
      refine pay_mono ?_
      have : 2 ≤ s/r := by rw [le_div_iff₀ h0]; exact h1
      linarith
    have := mul_le_mul_of_nonneg_left h2 h0.le
    unfold amount; linarith
  · have hs0 : 0 < s := by
      rcases hs.eq_or_lt with h2 | h2
      · rw [← h2,mul_zero] at h; nlinarith
      · exact h2
    have h2 := pay_inv (b:=2-s/r) (by have : s/r ≤ 2 := by rw [div_le_iff₀ h0]; exact h1.le
                                      linarith) (by have : 0 < s/r := by positivity
                                                    linarith)
    have h3 : amount r s*s ≤ r^2 := by
      have e : amount r s*s = r^2*(pay (2-s/r)*(2-(2-s/r))) := by unfold amount; field_simp; ring
      rw [e]
      exact mul_le_of_le_one_right (sq_nonneg r) h2
    refine le_of_mul_le_mul_right ?_ hs0
    nlinarith [mul_nonneg (sub_nonneg.mpr hrM) (show 0 ≤ M+r-s/2 by linarith)]

theorem amount_upper (hr : 0 ≤ r) (hM : 0 ≤ M) (hs : 0 ≤ s) (hs2 : s ≤ 2*M) (hC : 0 ≤ C)
    (h : M^2 ≤ C*s) : amount r s-r/2 ≤ C-M/2+5*max (r-M) 0 := by
  rcases le_total r M with h1 | h1
  · have := amount_under hr h1 hs hs2 hC h
    have := le_max_right (r-M) 0
    linarith
  · have h2 := amount_add hM (sub_nonneg.mpr h1) hs
    rw [add_sub_cancel] at h2
    have h3 := amount_under hM le_rfl hs hs2 hC h
    have := le_max_left (r-M) 0
    linarith

theorem amount_lower (hr : 0 ≤ r) (hs : 0 ≤ s) : amount M s-5*max (M-r) 0 ≤ amount r s := by
  rcases le_total r M with h1 | h1
  · have h2 := amount_add hr (sub_nonneg.mpr h1) hs
    rw [add_sub_cancel] at h2
    have := le_max_left (M-r) 0
    linarith
  · rcases le_total 0 M with h2 | h2
    · have := amount_mono h2 h1 hs
      have := le_max_right (M-r) 0
      linarith
    · have h3 : amount M s ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h2 (by linarith [pay_low (2-s/M)])
      have := amount_low hr s
      have := le_max_right (M-r) 0
      linarith

theorem amount_half (hr : 0 ≤ r) (hs2 : s ≤ 2*M) : r/2-2*max (M-r) 0 ≤ amount r s := by
  have h0 := le_max_right (M-r) 0
  have h1 := le_max_left (M-r) 0
  rcases hr.eq_or_lt with h2 | h2
  · rw [← h2,amount_zero]
    have := le_max_right (M-0) 0
    linarith
  rcases le_or_gt s (2*r) with h3 | h3
  · have h4 := pay_half (b:=2-s/r) (by have : s/r ≤ 2 := by rw [div_le_iff₀ h2]; exact h3
                                       linarith)
    have := mul_le_mul_of_nonneg_left h4 hr
    unfold amount; linarith
  · have h4 := pay_neg (b:=2-s/r) (by have : 2 ≤ s/r := by rw [le_div_iff₀ h2]; exact h3.le
                                      linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 hr
    have h6 : r*(1/2+(2-s/r)) = r/2+2*r-s := by field_simp; ring
    unfold amount; linarith

/-- The payment covers the first ranks and the deep ranks together. -/
theorem payment {a P β : ℝ} (ha : 0 ≤ a) (hP : 0 < P) (hB : 0 ≤ B) (hBM : B ≤ 2*M) (hβ : 0 < β)
    (h : 2*a+M/(8*P) ≤ β) : ∃ z, z = P+(amount M (2*M-B)-M/2)/(4*β) ∧ P ≤ z ∧ a+B/(4*z) ≤ β := by
  have hM : 0 ≤ M := by linarith
  refine ⟨_,rfl,?_,?_⟩
  · have h1 := amount_half (s:=2*M-B) (M:=M) hM (by linarith)
    rw [sub_self,max_self,mul_zero,sub_zero] at h1
    have : 0 ≤ (amount M (2*M-B)-M/2)/(4*β) := div_nonneg (by linarith) (by positivity)
    linarith
  rcases hM.eq_or_lt with h0 | h0
  · have hB0 : B = 0 := by linarith
    have h1 : 0 ≤ M/(8*P) := by positivity
    rw [hB0,zero_div]; linarith
  have e : amount M (2*M-B) = M*pay (B/M) := by unfold amount; congr 2; field_simp; ring
  rw [e]
  set b := B/M with hb
  have hB' : B = M*b := by rw [hb]; field_simp
  obtain ⟨x,hx⟩ : ∃ x, x = a/β := ⟨_,rfl⟩
  have hax : a = β*x := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h1 : M ≤ 8*P*(β*(1-2*x)) := by
    have h2 : M/(8*P) ≤ β*(1-2*x) := by rw [hax] at h; linarith
    rwa [div_le_iff₀' (by positivity)] at h2
  have hx1 : 0 < 1-2*x := by
    by_contra h2
    have : 8*P*(β*(1-2*x)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos hβ.le (not_lt.mp h2))
    linarith
  have h2 : (1-x)*(x/(1-2*x)+pay b) ≥ b := by
    have hx2 : 0 < 1-x := by linarith
    obtain ⟨τ,hτ⟩ : ∃ τ, τ = -log (1-x) := ⟨_,rfl⟩
    have h3 : τ ≤ x/(1-x) := by
      have h4 := one_sub_inv_le_log_of_pos hx2
      have : x/(1-x) = (1-x)⁻¹-1 := by field_simp; ring
      rw [hτ,this]; linarith
    have h4 : x/(1-x) ≤ (1-x)*(x/(1-2*x)) := by
      rw [mul_div_assoc',div_le_div_iff₀ hx2 hx1]
      nlinarith [mul_nonneg hx0 (sq_nonneg x)]
    have h5 : x ≤ x/(1-x) := by rw [le_div_iff₀ hx2]; nlinarith
    have hbp := bend_pos
    have h6 : bend*(b-1)+1-τ ≤ (1-x)*exp (bend*(b-1)) := by
      have h7 := add_one_le_exp (bend*(b-1)-τ)
      have h8 : exp (bend*(b-1)-τ) = (1-x)*exp (bend*(b-1)) := by
        rw [hτ,sub_neg_eq_add,exp_add,exp_log hx2,mul_comm]
      linarith
    have h7 : (bend*(b-1)+1-τ)/bend ≤ (1-x)*exp (bend*(b-1))/bend := by gcongr
    have h8 : (bend*(b-1)+1-τ)/bend = b-1+1/bend-τ/bend := by field_simp
    have h9 : (1-x)*pay b = (1-x)*(1-1/bend)+(1-x)*exp (bend*(b-1))/bend := by unfold pay; ring
    rw [mul_add,h9]
    have hτ1 : τ/bend ≤ x/(1-x)*(1/bend) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have hi : 1/bend ≤ 1 := by rw [div_le_one hbp]; linarith [bend_low]
    have h10 : x*(1-1/bend) ≤ x/(1-x)*(1-1/bend) := mul_le_mul_of_nonneg_right h5 (by linarith)
    nlinarith
  have hz : 0 < P+(M*pay b-M/2)/(4*β) := by
    by_contra h3
    have h4 : 0 ≤ (M*pay b-M/2)/(4*β) := by
      have : 1/2 ≤ pay b := pay_half (by positivity)
      exact div_nonneg (by nlinarith) (by positivity)
    linarith
  have h3 : B/(4*(P+(M*pay b-M/2)/(4*β))) ≤ β*(1-x) := by
    rw [div_le_iff₀ (by positivity)]
    have h4 : β*(1-x)*(4*(P+(M*pay b-M/2)/(4*β))) = (1-x)*(4*β*P+M*pay b-M/2) := by field_simp; ring
    rw [h4,hB']
    have h5 : M/(2*(1-2*x)) ≤ 4*β*P := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h6 : M/(2*(1-2*x))-M/2 = M*(x/(1-2*x)) := by field_simp; ring
    calc M*b ≤ M*((1-x)*(x/(1-2*x)+pay b)) := mul_le_mul_of_nonneg_left h2 hM
      _ = (1-x)*(M/(2*(1-2*x))-M/2+M*pay b) := by rw [h6]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [hax]
  linarith

#print axioms JointRanks.Curve.amount_upper
#print axioms JointRanks.Curve.payment
end JointRanks.Curve
