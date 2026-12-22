import Exact
import Mathlib.Analysis.Real.Sqrt

/-! Decimal claims of Section 1, from the rational recursion. Every
comparison is a closed rational inequality checked by the kernel. -/
namespace JointRanks

/-- C = .2981736811… -/
theorem constant_digits : (2981736811:ℝ)/10^10 < V 0 ∧ V 0 < (2981736812:ℝ)/10^10 := by
  have h := rational_bracket 60 (by norm_num)
  have h1 : (2981736811:ℚ)/10^10 < exactBack 0 1 60 := by decide +kernel
  have h2 : exactBack (1/(2*((60:ℕ):ℚ))) 1 60 < (2981736812:ℚ)/10^10 := by decide +kernel
  have h1' : (((2981736811:ℚ)/10^10 : ℚ) : ℝ) < (exactBack 0 1 60 : ℝ) := by exact_mod_cast h1
  have h2' : (exactBack (1/(2*((60:ℕ):ℚ))) 1 60 : ℝ) < (((2981736812:ℚ)/10^10 : ℚ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h1' h2' h
  exact ⟨h1'.trans_le h.1,h.2.trans_lt h2'⟩

theorem root_digits {v a e : ℝ} (ha : 0 < a) (he : 0 < e)
    (h1 : (a-e)^2 < 4*v) (h2 : 4*v < (a+e)^2) : |2*√v - a| < e := by
  have hv : 0 ≤ v := by nlinarith [sq_nonneg (a-e)]
  have h : (2*√v)^2 = 4*v := by rw [mul_pow,Real.sq_sqrt hv];norm_num
  have hs := Real.sqrt_nonneg v
  rw [abs_lt]
  constructor
  · by_contra! hc
    nlinarith
  · by_contra! hc
    nlinarith

/-- One row of the table of limiting ratios, 2√V(1/(8c²)) at c = k/4,
to within half a unit in the sixth decimal. -/
theorem table_row (k n : ℕ) (a : ℚ) (ha : 1/10^6 < a)
    (cut : 1 ≤ 2*(1+(n:ℚ))*(2/(k:ℚ)^2))
    (h1 : (a-1/(2*10^6))^2 < 4*exactBack (2/(k:ℚ)^2) 1 n)
    (h2 : 4*exactBack (2/(k:ℚ)^2) 1 n < (a+1/(2*10^6))^2) :
    |2*√(V (2/(k:ℝ)^2)) - a| < 1/(2*10^6) := by
  have hv := rational_value (2/(k:ℚ)^2) n cut
  push_cast at hv
  rw [hv]
  have h1' : (((a-1/(2*10^6))^2 : ℚ) : ℝ) < ((4*exactBack (2/(k:ℚ)^2) 1 n : ℚ) : ℝ) := by
    exact_mod_cast h1
  have h2' : ((4*exactBack (2/(k:ℚ)^2) 1 n : ℚ) : ℝ) < (((a+1/(2*10^6))^2 : ℚ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h1' h2'
  have ha' : ((1:ℝ)/10^6) < a := by
    have h : ((1/10^6 : ℚ) : ℝ) < (a:ℝ) := by exact_mod_cast ha
    push_cast at h
    exact h
  exact root_digits (lt_trans (by norm_num) ha') (by norm_num) h1' h2'

/-- The six columns c = 0.5, 0.75, 1, 1.25, 1.5, 2 of the table. -/
theorem transition_table :
    |2*√(V (2/((2:ℕ):ℝ)^2)) - (1414214/10^6 : ℚ)| < 1/(2*10^6) ∧
    |2*√(V (2/((3:ℕ):ℝ)^2)) - (1135924/10^6 : ℚ)| < 1/(2*10^6) ∧
    |2*√(V (2/((4:ℕ):ℝ)^2)) - (1097943/10^6 : ℚ)| < 1/(2*10^6) ∧
    |2*√(V (2/((5:ℕ):ℝ)^2)) - (1092877/10^6 : ℚ)| < 1/(2*10^6) ∧
    |2*√(V (2/((6:ℕ):ℝ)^2)) - (1092209/10^6 : ℚ)| < 1/(2*10^6) ∧
    |2*√(V (2/((8:ℕ):ℝ)^2)) - (1092107/10^6 : ℚ)| < 1/(2*10^6) :=
  ⟨table_row 2 1 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel),
   table_row 3 2 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel),
   table_row 4 4 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel),
   table_row 5 6 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel),
   table_row 6 9 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel),
   table_row 8 16 _ (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)⟩

#print axioms JointRanks.constant_digits
#print axioms JointRanks.transition_table
end JointRanks
