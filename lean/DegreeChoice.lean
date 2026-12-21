import BallotCost
import Domination
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-! The same truncated degree works for all three obligations in the
proof: observation budget, pointwise shortfall and weighted cost. -/
noncomputable section
namespace JointRanks
open Real
variable {D : ℕ}

def degreeAt (D : ℕ) (j : ℝ) := min D ⌊√(1+3*j/4)⌋₊

theorem degree_bounds (hd : 0 < D) {j : ℝ} (hj : 0 < j) :
    0 < degreeAt D j ∧ degreeAt D j ≤ D ∧
      (degreeAt D j:ℝ)^2 - 1 ≤ 3*j/4 ∧
      ((degreeAt D j:ℝ) = D ∨ 3*j ≤ 16*(degreeAt D j:ℝ)^2) := by
  let a := √(1+3*j/4)
  have ha : a^2 = 1+3*j/4 := sq_sqrt (by positivity)
  have ha0 : 0 ≤ a := sqrt_nonneg _
  have ha1 : 1 ≤ a := by nlinarith
  have hf : 1 ≤ ⌊a⌋₊ := Nat.le_floor (by simpa using ha1)
  have hl : degreeAt D j ≤ ⌊a⌋₊ := min_le_right _ _
  have hu : (degreeAt D j:ℝ) ≤ a :=
    (Nat.cast_le.mpr hl).trans (Nat.floor_le ha0)
  refine ⟨lt_min hd hf,min_le_left _ _,?_,?_⟩
  · nlinarith only [ha,pow_le_pow_left₀ (by positivity) hu 2]
  rcases le_total D ⌊a⌋₊ with h|h
  · exact Or.inl (by rw [show degreeAt D j = D from min_eq_left h])
  right
  rw [show degreeAt D j = ⌊a⌋₊ from min_eq_right h]
  have he : (1:ℝ) ≤ ⌊a⌋₊ := by exact_mod_cast hf
  have h2 : a ≤ 2*(⌊a⌋₊:ℝ) := by linarith only [he,Nat.lt_floor_add_one a]
  nlinarith only [ha,pow_le_pow_left₀ ha0 h2 2]

theorem priced_ballot (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x)
    {J : ℝ} (hj : 1 ≤ J) {n : ℕ} (hm : (n:ℝ) ≤ J)
    {y : ℕ → ℝ} (hy : ∀ i < n, 0 ≤ y i) (hd : 0 < D) :
    let R := (xs.length:ℝ)+1
    prefixCost 1 1 xs +
      tailCost R (max (1-xs.sum) 0) n y (fun i => degreeAt D (R+i)) ≤
        V (allowance R J D / 4) := by
  intro R
  refine ballot_cost xs hx hj hm hy _ (fun i _ => ?_)
  have h := degree_bounds hd (show (0:ℝ) < xs.length+1+i by positivity)
  exact ⟨h.1,h.2.2.2⟩

#print axioms degree_bounds
#print axioms priced_ballot
end JointRanks
