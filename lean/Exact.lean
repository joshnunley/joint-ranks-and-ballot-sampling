import Value
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-! A direct rational recurrence for the transition example. The cutoff is a
precondition, never inferred from a rounded floating-point comparison. -/
namespace JointRanks

def exactStep (j : ℕ) (v : ℚ) : ℚ :=
  if 1 ≤ 2*(j : ℚ)*v then v else 1/(4*(j : ℚ)*(1-j*v))

def exactBack (L : ℚ) (j : ℕ) : ℕ → ℚ
  | 0 => L
  | n+1 => exactStep j (exactBack L (j+1) n)

theorem cast_back (L : ℚ) (j n : ℕ) :
    (exactBack L j n : ℝ) = backward L j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [exactBack,backward,exactStep,step,← ih]
    split
    next h =>
      rw [if_pos (by exact_mod_cast h)]
    next h =>
      rw [if_neg (by exact_mod_cast h)]
      push_cast
      rfl

theorem rational_value (L : ℚ) (n : ℕ) (cut : 1 ≤ 2*(1+(n:ℚ))*L) :
    V L = (exactBack L 1 n : ℝ) := by
  rw [cast_back]
  exact finite_value n (by exact_mod_cast cut)

theorem rational_bracket (n : ℕ) (hn : 0 < n) :
    (exactBack 0 1 n : ℝ) ≤ V 0 ∧ V 0 ≤ (exactBack (1/(2*(n:ℚ))) 1 n : ℝ) := by
  rw [cast_back,cast_back]
  push_cast
  exact zero_bracket n hn

#print axioms cast_back
#print axioms rational_value
#print axioms rational_bracket
end JointRanks
