import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The degree cost of Section 6. A polynomial of degree v has coefficients of
size exp (F n v) in the binomial basis of degree n. -/
noncomputable section
namespace JointRanks.Degree
open Real

/-- The function I. -/
def rate (x : ℝ) : ℝ := ((1+x)*log (1+x)+(1-x)*log (1-x))/2
/-- The function F. -/
def cost (n v : ℝ) : ℝ := n*rate (v/n)

theorem rate_zero : rate 0 = 0 := by simp [rate]
theorem rate_one : rate 1 = log 2 := by unfold rate; norm_num
theorem cost_zero (n : ℝ) : cost n 0 = 0 := by simp [cost,rate_zero]
theorem cost_self {n : ℝ} (hn : n ≠ 0) : cost n n = n*log 2 := by
  unfold cost; rw [div_self hn,rate_one]

/-- One of the two terms in the comparison with another weight. -/
theorem gibbs_term {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : a*log b ≤ a*log a + (b-a) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]; simp [hb.le]
  · have h1 := log_le_sub_one_of_pos (div_pos hb h)
    rw [log_div hb.ne' h.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 ha
    have h3 : a*(b/a-1) = b-a := by field_simp
    linarith

theorem gibbs {x s : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hs : 0 ≤ s) (hs1 : s < 1) :
    ((1+x)*log (1+s)+(1-x)*log (1-s))/2 ≤ rate x := by
  have h1 := gibbs_term (a:=1+x) (b:=1+s) (by linarith) (by linarith)
  have h2 := gibbs_term (a:=1-x) (b:=1-s) (by linarith) (by linarith)
  unfold rate
  linarith

/-- The maximum of the weight that appears on a circle. -/
theorem circle_weight {n v : ℕ} (hv : v ≤ n) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    √(1-s^2)^(n-v)*(1+s)^v ≤ exp (cost n v) := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have : v = 0 := by omega
    subst this; subst h0
    simp [cost]
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h0
  rcases hs1.eq_or_lt with h1 | h1
  · rcases hv.eq_or_lt with h2 | h2
    · rw [h1,h2,cost_self hn.ne',Nat.sub_self,pow_zero,one_mul,mul_comm,exp_mul,exp_log (by norm_num)]
      norm_num
    · rw [h1]
      have : √(1-(1:ℝ)^2) = 0 := by norm_num
      rw [this,zero_pow (by omega),zero_mul]
      exact (exp_pos _).le
  · have p1 : 0 < 1+s := by linarith
    have p2 : 0 < 1-s := by linarith
    have p3 : 0 < 1-s^2 := by nlinarith
    have hg := gibbs (x:=(v:ℝ)/n) (by positivity)
      ((div_le_one hn).mpr (by exact_mod_cast hv)) hs h1
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow,
      log_sqrt p3.le,show 1-s^2 = (1+s)*(1-s) by ring,log_mul p1.ne' p2.ne',Nat.cast_sub hv]
    unfold cost
    calc _ = n*(((1+(v:ℝ)/n)*log (1+s)+(1-(v:ℝ)/n)*log (1-s))/2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hn.le

/-- Factors beyond degree n make the weight small away from the real point. -/
theorem circle_decay {N n v : ℕ} (hv : v ≤ n) (hn : n ≤ N) {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    √(1-s^2)^(N-v)*(1+s)^v ≤ exp (cost n v) * exp (-(((N:ℝ)-n)/2*s^2)) := by
  have h1 : √(1-s^2) ≤ exp (-(s^2/2)) := by
    have h2 := add_one_le_exp (-s^2)
    calc √(1-s^2) ≤ √(exp (-s^2)) := sqrt_le_sqrt (by linarith)
      _ = exp (-s^2/2) := (exp_half _).symm
      _ = _ := by congr 1; ring
  have h3 : √(1-s^2)^(N-n) ≤ exp (-(((N:ℝ)-n)/2*s^2)) := by
    calc _ ≤ exp (-(s^2/2))^(N-n) := pow_le_pow_left₀ (sqrt_nonneg _) h1 _
      _ = _ := by rw [← exp_nat_mul,Nat.cast_sub hn]; congr 1; ring
  calc _ = (√(1-s^2)^(n-v)*(1+s)^v)*√(1-s^2)^(N-n) := by
        rw [show N-v = (n-v)+(N-n) by omega,pow_add]; ring
    _ ≤ _ := mul_le_mul (circle_weight hv hs hs1) h3 (by positivity) (exp_pos _).le

#print axioms JointRanks.Degree.circle_decay
end JointRanks.Degree
