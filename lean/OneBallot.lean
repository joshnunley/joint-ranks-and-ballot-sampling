import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The one-ballot optimization in the joint-ranks paper. The variable y is the
mass left after the current position. All values and strategies are real. -/
noncomputable section
namespace JointRanks

def step (j v : ℝ) : ℝ :=
  if 1 ≤ 2*j*v then v else 1/(4*j*(1-j*v))

def residual (j v z : ℝ) : ℝ :=
  if 1 ≤ 2*j*v then z else z/(2*(1-j*v))

theorem step_upper {j v z y : ℝ} (hj : 0 < j) (hy : 0 ≤ y) (hyz : y ≤ z) :
    (z-y)*y/j + v*y^2 ≤ step j v*z^2 := by
  unfold step
  split
  next h =>
    have hz := hy.trans hyz
    have hv : 0 ≤ j*v := by linarith
    have H : 0 ≤ j*v*z + j*v*y - y := by
      nlinarith [mul_nonneg hv (sub_nonneg.mpr hyz), mul_le_mul_of_nonneg_right h hy]
    rw [div_add', div_le_iff₀ hj] <;> first | exact hj.ne' | nlinarith [mul_nonneg (sub_nonneg.mpr hyz) H]
  next h =>
    have hp : 0 < 1-j*v := by linarith
    field_simp
    nlinarith [sq_nonneg (z-2*(1-j*v)*y)]

theorem step_attained {j v z : ℝ} (hj : 0 < j) (hz : 0 < z) :
    0 < residual j v z ∧ residual j v z ≤ z ∧
      (z-residual j v z)*residual j v z/j + v*(residual j v z)^2 = step j v*z^2 := by
  unfold step residual
  split
  next h => simp [hz]
  next h =>
    have hp : 0 < 1-j*v := by linarith
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge h) hz]
    · field_simp
      ring

#print axioms step_upper
#print axioms step_attained
end JointRanks
