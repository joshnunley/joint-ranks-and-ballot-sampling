import Tally
import PayCurve

/-! A product of independent factors estimates the payment of a name. -/
noncomputable section
namespace JointRanks
open Finset Real Curve
variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}

/-- One factor. -/
def tilt (r : ℝ) (f : Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ := 1+(1+f ω/r)*bend/N
/-- The estimate from N draws. -/
def stake (r : ℝ) (f : Ω → ℝ) (N : ℕ) (s : ℕ → Ω) : ℝ :=
  r*(1-1/bend+(∏ i ∈ range N, tilt r f N (s i))/bend)

variable {f : Ω → ℝ} {r s D W : ℝ} {N : ℕ}

omit [Fintype Ω] [Nonempty Ω] in
theorem tilt_bounds (hr : 0 < r) (hf : ∀ ω, |f ω| ≤ D) (hN : (1+D/r)*4 ≤ N) (hN0 : 0 < N) (ω : Ω) :
    |(1+f ω/r)*bend/N| ≤ 2/5 := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN0
  have hb := bend_pos
  have h1 : |1+f ω/r| ≤ 1+D/r := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_div,abs_of_pos hr]
    have := hf ω
    gcongr
  rw [abs_div,abs_mul,abs_of_pos hb,abs_of_pos hN',div_le_iff₀ hN']
  have h2 : (|1+f ω/r|)*bend ≤ (1+D/r)*(8/5) :=
    mul_le_mul h1 bend_high hb.le ((abs_nonneg _).trans h1)
  linarith

omit [Fintype Ω] [Nonempty Ω] in
theorem stake_nonneg (hr : 0 < r) (hf : ∀ ω, |f ω| ≤ D) (hN : (1+D/r)*4 ≤ N) (hN0 : 0 < N)
    (s : ℕ → Ω) : 0 ≤ stake r f N s := by
  have hb := bend_pos
  have h1 : 0 ≤ ∏ i ∈ range N, tilt r f N (s i) := prod_nonneg fun i _ => by
    have := (abs_le.mp (tilt_bounds hr hf hN hN0 (s i))).1
    unfold tilt; linarith
  have h2 : 1/bend ≤ 1 := by rw [div_le_one hb]; linarith [bend_low]
  have h3 : 0 ≤ (∏ i ∈ range N, tilt r f N (s i))/bend := by positivity
  exact mul_nonneg hr.le (by linarith)

theorem stake_mean (hs : ∑ ω, p ω = 1) (hm : ∑ ω, p ω*f ω = -s) :
    draws p N (stake r f N) = r*(1-1/bend+(1+(1-s/r)*bend/N)^N/bend) := by
  have h1 : (fun s => stake r f N s) = fun s => r/bend*(∏ i ∈ range N, tilt r f N (s i))+r*(1-1/bend) := by
    funext s; unfold stake; ring
  have h2 : draws p N (stake r f N) = r/bend*draws p N (fun s => ∏ i ∈ range N, tilt r f N (s i))+
      r*(1-1/bend) := by
    change draws p N (fun s => stake r f N s) = _
    rw [h1,draws_affine hs]
  rw [h2,draws_prod N (tilt r f N)]
  have h3 : ∑ ω, p ω*tilt r f N ω = 1+(1-s/r)*bend/N := by
    have h4 (ω : Ω) : p ω*tilt r f N ω = (1+bend/N)*p ω+bend/(r*N)*(p ω*f ω) := by
      unfold tilt; ring
    simp only [h4,sum_add_distrib,← mul_sum,hs,hm]; ring
  rw [h3]; ring

theorem amount_exp (_hr : 0 < r) (s : ℝ) :
    amount r s = r*(1-1/bend+exp ((1-s/r)*bend)/bend) := by
  unfold amount pay
  congr 4; ring

omit [Nonempty Ω] in
theorem mean_tilt (hr : 0 < r) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) (hm : ∑ ω, p ω*f ω = -s)
    (hf : ∀ ω, |f ω| ≤ D) (hN : (1+D/r)*4 ≤ N) (hN0 : 0 < N) : |(1-s/r)*bend/N| ≤ 2/5 := by
  have h3 : (1-s/r)*bend/N = ∑ ω, p ω*((1+f ω/r)*bend/N) := by
    have h4 (ω : Ω) : p ω*((1+f ω/r)*bend/N) = bend/N*p ω+bend/(r*N)*(p ω*f ω) := by ring
    simp only [h4,sum_add_distrib,← mul_sum,hs,hm]; ring
  rw [h3]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ ω, p ω*(2/5) := sum_le_sum fun ω _ => by
        rw [abs_mul,abs_of_nonneg (hp ω)]
        exact mul_le_mul_of_nonneg_left (tilt_bounds hr hf hN hN0 ω) (hp ω)
    _ = 2/5 := by rw [← sum_mul,hs,one_mul]

theorem stake_upper (hr : 0 < r) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) (hm : ∑ ω, p ω*f ω = -s)
    (hf : ∀ ω, |f ω| ≤ D) (hN : (1+D/r)*4 ≤ N) (hN0 : 0 < N) :
    draws p N (stake r f N) ≤ amount r s := by
  have hN' : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hb := bend_pos
  rw [stake_mean hs hm,amount_exp hr]
  have h1 := mean_tilt hr hp hs hm hf hN hN0
  set y := (1-s/r)*bend
  have h2 : (1+y/N)^N ≤ exp y := by
    have h3 : 1+y/N ≤ exp (y/N) := by linarith [add_one_le_exp (y/N)]
    refine (pow_le_pow_left₀ (by linarith [(abs_le.mp h1).1]) h3 N).trans_eq ?_
    rw [← exp_nat_mul]; congr 1; field_simp
  gcongr

theorem exp_low {x : ℝ} (h : |x| ≤ 2/5) : exp (x-x^2) ≤ 1+x := by
  obtain ⟨h1,h2⟩ := abs_le.mp h
  rcases le_total 0 x with h0 | h0
  · refine (exp_small (abs_le.mpr ⟨by nlinarith,by nlinarith⟩)).trans ?_
    have h3 : (x-x^2)^2 ≤ x^2 := pow_le_pow_left₀ (by nlinarith) (by nlinarith) 2
    linarith
  · obtain ⟨w,hw⟩ : ∃ w, w = x^2-x := ⟨_,rfl⟩
    have hw0 : 0 ≤ w := by rw [hw]; nlinarith
    have h3 := quadratic_le_exp_of_nonneg hw0
    have h4 : exp (x-x^2)*exp w = 1 := by rw [← exp_add,hw,show x-x^2+(x^2-x) = 0 by ring,exp_zero]
    have h5 : exp (x-x^2)*(1+w+w^2/2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans_eq h4
    have h6 : 1 ≤ (1-w+w^2/2)*(1+w+w^2/2) := by nlinarith [sq_nonneg (w^2)]
    have h7 : exp (x-x^2) ≤ 1-w+w^2/2 :=
      le_of_mul_le_mul_right (h5.trans h6) (by positivity)
    have h8 : (1-x)^2 ≤ 2 := by nlinarith
    have h9 : w^2 = x^2*(1-x)^2 := by rw [hw]; ring
    nlinarith [mul_le_mul_of_nonneg_left h8 (sq_nonneg x)]

theorem stake_lower (hr : 0 < r) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) (hm : ∑ ω, p ω*f ω = -s)
    (hs0 : 0 ≤ s) (hf : ∀ ω, |f ω| ≤ D) (hN : (1+D/r)*4 ≤ N) (hN0 : 0 < N) :
    amount r s-13*r/N ≤ draws p N (stake r f N) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN0
  have hb := bend_pos
  rw [stake_mean hs hm,amount_exp hr]
  have h1 := mean_tilt hr hp hs hm hf hN hN0
  have hy : (1-s/r)*bend ≤ 8/5 := by
    have : 0 ≤ s/r := by positivity
    nlinarith [bend_high]
  set y := (1-s/r)*bend
  have h2 : exp y-13/N ≤ (1+y/N)^N := by
    have h3 := pow_le_pow_left₀ (exp_pos _).le (exp_low h1) N
    rw [← exp_nat_mul] at h3
    have e : (N:ℝ)*(y/N-(y/N)^2) = y+-(y^2/N) := by field_simp; ring
    rw [e,exp_add] at h3
    have h4 := add_one_le_exp (-(y^2/N))
    have h5 := mul_le_mul_of_nonneg_left h4 (exp_pos y).le
    have h6 : exp y*y^2 ≤ 13 := by
      rcases le_total y 0 with h7 | h7
      · have h8 := quadratic_le_exp_of_nonneg (neg_nonneg.mpr h7)
        have h9 : exp y*exp (-y) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
        have h10 := mul_le_mul_of_nonneg_left h8 (exp_pos y).le
        rw [h9] at h10
        nlinarith [exp_pos y,mul_nonneg (exp_pos y).le (neg_nonneg.mpr h7)]
      · have h8 : exp y ≤ 5 := by
          refine (exp_le_exp.mpr hy).trans ?_
          have h3 : exp (8/5:ℝ)^5 = exp 1^8 := by
            rw [← exp_nat_mul,← exp_nat_mul]; norm_num
          have h4 : exp 1^8 ≤ (2.7182818286:ℝ)^8 :=
            pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 8
          refine le_of_pow_le_pow_left₀ (n:=5) (by norm_num) (by norm_num) ?_
          rw [h3]
          exact h4.trans (by norm_num)
        have h9 : y^2 ≤ 64/25 := by nlinarith
        calc _ ≤ 5*(64/25) := mul_le_mul h8 h9 (sq_nonneg _) (by norm_num)
          _ ≤ 13 := by norm_num
    have h7 : exp y*(y^2/N) ≤ 13/N := by rw [mul_div_assoc']; gcongr
    linarith
  have h3 : (exp y-13/N)/bend ≤ (1+y/N)^N/bend := by gcongr
  have h4 : 13/N/bend ≤ 13/(N:ℝ) := div_le_self (by positivity) (by linarith [bend_low])
  have h5 : 13*r/N = r*(13/N) := by ring
  rw [h5,← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  rw [sub_div] at h3
  linarith

/-- Truncation loses little. -/
theorem stake_cut {t : ℝ} (ht : 0 < t) (hr : 0 < r) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hm : ∑ ω, p ω*f ω = -s) (hs0 : 0 ≤ s) (hW : ∑ ω, p ω*f ω^2 ≤ W) (hN0 : 0 < N) :
    draws p N (stake r f N)-r^2*(1+exp (4+6*(1+W/r^2)/N))/(4*t) ≤
      draws p N (fun s => min (stake r f N s) t) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN0
  have hb := bend_pos
  have hb1 : 1/bend ≤ 1 := by rw [div_le_one hb]; linarith [bend_low]
  have h1 (s : ℕ → Ω) : stake r f N s ≤ min (stake r f N s) t+
      (r^2/(4*t)+r^2/(4*t)*∏ i ∈ range N, tilt r f N (s i)^2) := by
    have h2 : stake r f N s-stake r f N s^2/(4*t) ≤ min (stake r f N s) t := by
      refine le_min (sub_le_self _ (by positivity)) ?_
      have : 0 ≤ (stake r f N s-2*t)^2/(4*t) := by positivity
      have e : (stake r f N s-2*t)^2/(4*t) = stake r f N s^2/(4*t)-stake r f N s+t := by
        field_simp; ring
      linarith
    have h3 : stake r f N s^2 ≤ r^2*(1+(∏ i ∈ range N, tilt r f N (s i))^2) := by
      unfold stake
      set z := ∏ i ∈ range N, tilt r f N (s i)
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg r)
      have e : 1-1/bend+z/bend = (1-1/bend)*1+1/bend*z := by ring
      rw [e]
      have h0 : 0 ≤ 1/bend := by positivity
      generalize 1/bend = b at *
      nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr hb1)) (sq_nonneg (1-z)),sq_nonneg z]
    have h4 : stake r f N s^2/(4*t) ≤ r^2*(1+(∏ i ∈ range N, tilt r f N (s i))^2)/(4*t) := by gcongr
    rw [prod_pow]
    have h5 : r^2*(1+(∏ i ∈ range N, tilt r f N (s i))^2)/(4*t) =
        r^2/(4*t)+r^2/(4*t)*(∏ i ∈ range N, tilt r f N (s i))^2 := by ring
    linarith
  have h2 := draws_mono hp N h1
  rw [draws_plus,draws_add hs,draws_scale,draws_prod N fun ω => tilt r f N ω^2] at h2
  have h3 : ∑ ω, p ω*tilt r f N ω^2 ≤ exp (1/N*(4+6*(1+W/r^2)/N)) := by
    have h4 (ω : Ω) : p ω*tilt r f N ω^2 = (1+2*(bend/N)+(bend/N)^2)*p ω+
        (2*(bend/N)/r+2*(bend/N)^2/r)*(p ω*f ω)+(bend/N)^2/r^2*(p ω*f ω^2) := by
      unfold tilt; field_simp; ring
    simp only [h4,sum_add_distrib,← mul_sum,hs,hm]
    have h5 : (bend/N)^2/r^2*∑ ω, p ω*f ω^2 ≤ (bend/N)^2/r^2*W :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    have h6 : 0 ≤ (2*(bend/N)/r+2*(bend/N)^2/r)*s := by positivity
    have h7 : (bend/N)^2 ≤ 6*(1/N)^2 := by
      rw [div_pow,div_pow,one_pow]
      have : bend^2 ≤ 6 := by nlinarith [bend_high]
      calc bend^2/(N:ℝ)^2 ≤ 6/(N:ℝ)^2 := by gcongr
        _ = _ := by ring
    have h8 : 0 ≤ W := (sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg _)).trans hW
    have h9 : (bend/N)^2*(1+W/r^2) ≤ 6*(1/N)^2*(1+W/r^2) :=
      mul_le_mul_of_nonneg_right h7 (by positivity)
    have h10 : 2*(bend/N) ≤ 1/N*4 := by
      have : bend/N ≤ 2/N := by gcongr; linarith [bend_high]
      have e : 1/(N:ℝ)*4 = 2*(2/N) := by ring
      linarith
    refine le_trans ?_ (add_one_le_exp _)
    have e1 : (bend/N)^2*(1+W/r^2) = (bend/N)^2+(bend/N)^2/r^2*W := by ring
    have e2 : 1/N*(4+6*(1+W/r^2)/N) = 1/N*4+6*(1/N)^2*(1+W/r^2) := by ring
    rw [e2]
    linarith
  have h4 := pow_le_pow_left₀ (sum_nonneg fun ω _ => mul_nonneg (hp ω) (sq_nonneg (tilt r f N ω))) h3 N
  rw [← exp_nat_mul] at h4
  have e : (N:ℝ)*(1/N*(4+6*(1+W/r^2)/N)) = 4+6*(1+W/r^2)/N := by field_simp
  rw [e] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ r^2/(4*t) by positivity)
  have h6 : r^2*(1+exp (4+6*(1+W/r^2)/N))/(4*t) =
      r^2/(4*t)+r^2/(4*t)*exp (4+6*(1+W/r^2)/N) := by ring
  rw [h6]
  linarith

#print axioms JointRanks.stake_upper
#print axioms JointRanks.stake_lower
#print axioms JointRanks.stake_cut
end JointRanks
