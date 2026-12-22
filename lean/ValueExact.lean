import Stationary

/-! An exact formula for V(1/(2r)). The differences of the optimal infinite list and the
denominators of the continued fraction solve the same linear recurrence. A combination of
the two solves the finite recursion with the terminal value 1/(2r). -/
noncomputable section
namespace JointRanks.Stationary
open Finset

/-- Denominators of the continued fraction. -/
def denom : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | n+2 => 2*denom (n+1)-((n:ℝ)+1)/((n:ℝ)+2)*denom n

theorem denom_step (n : ℕ) : denom (n+2) = 2*denom (n+1)-((n:ℝ)+1)/((n:ℝ)+2)*denom n := rfl

theorem gap_linear (n : ℕ) : gap (n+2) = 2*gap (n+1)-((n:ℝ)+1)/((n:ℝ)+2)*gap n := by
  have h1 := gap_step (n+1)
  have h2 := left_succ (n+1)
  rw [left_gap,left_gap] at h2
  have hp : (n:ℝ)+2 ≠ 0 := by positivity
  push_cast at h1 h2
  rw [show (n:ℝ)+1+1 = n+2 by ring] at h1 h2
  have h3 : gap (n+2) = gap (n+1)-x (n+2)/((n:ℝ)+2) := by linarith
  rw [h3,show x (n+2) = ((n:ℝ)+1)*gap n-((n:ℝ)+2)*gap (n+1) by linarith]
  field_simp
  ring

theorem denom_grows (n : ℕ) : 1 ≤ denom n ∧ 1 ≤ denom (n+1)-denom n := by
  induction n with
  | zero => norm_num [denom]
  | succ n ih =>
    refine ⟨by linarith [ih.1,ih.2],?_⟩
    have hp : (0:ℝ) < (n:ℝ)+2 := by positivity
    have h : ((n:ℝ)+1)/((n:ℝ)+2)*denom n ≤ denom n :=
      mul_le_of_le_one_left (by linarith [ih.1]) ((div_le_one hp).mpr (by linarith))
    rw [denom_step]
    linarith [ih.2]

theorem denom_convex (n : ℕ) : denom (n+1)-denom n ≤ denom (n+2)-denom (n+1) := by
  have hp : (0:ℝ) < (n:ℝ)+2 := by positivity
  have h : ((n:ℝ)+1)/((n:ℝ)+2)*denom n ≤ denom n :=
    mul_le_of_le_one_left (by linarith [(denom_grows n).1]) ((div_le_one hp).mpr (by linarith))
  rw [denom_step]
  linarith

theorem gap_first : gap 1 = 2*gap 0-1 := by
  have h1 := gap_step 0
  have h2 := left_succ 0
  rw [left_gap,left_zero] at h2
  norm_num at h1 h2
  linarith

/-- The determinant of the two solutions. -/
theorem casorati (n : ℕ) : denom (n+1)*gap n-denom n*gap (n+1) = 1/((n:ℝ)+1) := by
  induction n with
  | zero => have h := gap_first; simp only [denom,zero_add]; norm_num; linarith
  | succ n ih =>
    have hp : (n:ℝ)+2 ≠ 0 := by positivity
    have hq : (n:ℝ)+1 ≠ 0 := by positivity
    have h : denom (n+2)*gap (n+1)-denom (n+1)*gap (n+2) =
        ((n:ℝ)+1)/((n:ℝ)+2)*(denom (n+1)*gap n-denom n*gap (n+1)) := by
      rw [denom_step,gap_linear]; ring
    rw [show n+1+1 = n+2 from rfl,h,ih]
    push_cast
    rw [show (n:ℝ)+1+1 = n+2 by ring]
    field_simp

/-- In terms of the list, (n+1) D (Q′−Q) + Q x = 1. -/
theorem casorati_list (n : ℕ) :
    ((n:ℝ)+1)*gap n*(denom (n+1)-denom n)+denom n*x (n+1) = 1 := by
  have h1 := casorati n
  have h2 := gap_step n
  have hq : (n:ℝ)+1 ≠ 0 := by positivity
  rw [div_eq_iff hq] at h2
  rw [eq_div_iff hq] at h1
  rw [h2]
  linarith

/-- The solution of the recurrence that stops at rank n+1. -/
def mixed (n k : ℕ) : ℝ := gap k+x (n+1)/((n:ℝ)+1)/(denom (n+1)-denom n)*denom k

/-- Mass before rank k+1 for that solution. -/
def spare (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ((k:ℝ)+1)*mixed n k

theorem mixed_pos (n k : ℕ) : 0 < mixed n k := by
  have h1 := gap_pos k
  have h2 := x_pos (n+1)
  have h3 := (denom_grows k).1
  have h4 := (denom_grows n).2
  unfold mixed
  positivity

theorem denom_slopes : Monotone fun n => denom (n+1)-denom n :=
  monotone_nat_of_le_succ denom_convex

theorem mixed_anti {n k : ℕ} (h : k ≤ n) : mixed n (k+1) ≤ mixed n k := by
  have h1 : denom (k+1)-denom k ≤ denom (n+1)-denom n := denom_slopes h
  have h2 := (denom_grows n).2
  have h3 := x_pos (n+1)
  have h4 : x (n+1)/((n:ℝ)+1) ≤ x (k+1)/((k:ℝ)+1) := by
    have : x (n+1) ≤ x (k+1) := (antitone_nat_of_succ_le fun i => (x_anti i).le) (by omega)
    have : (k:ℝ) ≤ n := Nat.cast_le.mpr h
    gcongr
    exact (x_pos _).le
  have h5 : x (n+1)/((n:ℝ)+1)/(denom (n+1)-denom n)*(denom (k+1)-denom k) ≤
      x (n+1)/((n:ℝ)+1) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have h6 := gap_step k
  unfold mixed
  linarith [mul_sub (x (n+1)/((n:ℝ)+1)/(denom (n+1)-denom n)) (denom (k+1)) (denom k)]

theorem mixed_flat (n : ℕ) : mixed n (n+1) = mixed n n := by
  have h2 := (denom_grows n).2
  have h6 := gap_step n
  have h5 : x (n+1)/((n:ℝ)+1)/(denom (n+1)-denom n)*(denom (n+1)-denom n) =
      x (n+1)/((n:ℝ)+1) := div_mul_cancel₀ _ (by linarith)
  unfold mixed
  linarith [mul_sub (x (n+1)/((n:ℝ)+1)/(denom (n+1)-denom n)) (denom (n+1)) (denom n)]

theorem spare_pos (n k : ℕ) : 0 < spare n k := by
  cases k with
  | zero => exact one_pos
  | succ k => exact mul_pos (by positivity) (mixed_pos n k)

theorem spare_eq (n k : ℕ) : spare n k = ((k:ℝ)+1)*(2*mixed n k-mixed n (k+1)) := by
  cases k with
  | zero =>
    have h := gap_first
    simp only [spare,mixed,denom,zero_add]
    push_cast
    linear_combination h
  | succ k =>
    have hp : (k:ℝ)+2 ≠ 0 := by positivity
    simp only [spare,mixed]
    rw [show k+1+1 = k+2 from rfl,gap_linear,denom_step]
    push_cast
    rw [show (k:ℝ)+1+1 = k+2 by ring]
    field_simp
    ring

theorem mixed_step {n k : ℕ} (h : k ≤ n) :
    step ((k:ℝ)+1) (mixed n (k+1)/(2*spare n (k+1))) = mixed n k/(2*spare n k) := by
  have h1 := mixed_pos n k
  have h2 := mixed_anti h
  have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
  have hq : 0 < 2*mixed n k-mixed n (k+1) := by linarith
  have hv : ((k:ℝ)+1)*(mixed n (k+1)/(2*spare n (k+1))) = mixed n (k+1)/(2*mixed n k) := by
    rw [spare]; field_simp
  rw [spare_eq n k]
  unfold step
  split
  next hc =>
    rw [mul_assoc,hv] at hc
    have he : mixed n (k+1) = mixed n k := by
      refine le_antisymm h2 ?_
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hc
      linarith
    rw [spare,he,show 2*mixed n k-mixed n k = mixed n k by ring]
  next =>
    rw [hv]
    field_simp
    norm_num

theorem back_mixed (n i k : ℕ) (h : k+i = n) :
    backward (1/(2*((n:ℝ)+1))) (k+1) i = mixed n k/(2*spare n k) := by
  induction i generalizing k with
  | zero =>
    obtain rfl : k = n := by omega
    have h1 := mixed_pos k k
    rw [backward,spare_eq,mixed_flat]
    field_simp
    ring
  | succ i ih =>
    rw [backward,ih (k+1) (by omega)]
    have := mixed_step (n:=n) (k:=k) (by omega)
    push_cast
    exact this

/-- Exact value with a terminal reward of 1/(2(n+1)). -/
theorem value_exact (n : ℕ) :
    V (1/(2*((n:ℝ)+1))) = V 0+x (n+1)/(2*((n:ℝ)+1)*(denom (n+1)-denom n)) := by
  have h4 := (denom_grows n).2
  have hq : denom (n+1)-denom n ≠ 0 := by linarith
  rw [finite_value n (by field_simp; linarith),back_mixed n n 0 (by omega),spare,mixed,value_zero,
    rate_zero,denom]
  field_simp

/-- The excess over V(0) in terms of the list and one denominator. -/
theorem excess_exact (n : ℕ) :
    (V (1/(2*((n:ℝ)+1)))-V 0)*(2*(1-denom n*x (n+1))) = x (n+1)*gap n := by
  have h4 := (denom_grows n).2
  have hq : denom (n+1)-denom n ≠ 0 := by linarith
  have h : 1-denom n*x (n+1) = ((n:ℝ)+1)*gap n*(denom (n+1)-denom n) := by linarith [casorati_list n]
  rw [value_exact,add_sub_cancel_left,h]
  field_simp

#print axioms JointRanks.Stationary.casorati
#print axioms JointRanks.Stationary.value_exact
#print axioms JointRanks.Stationary.excess_exact
end JointRanks.Stationary
