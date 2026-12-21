import Electorates

/-! The displayed bound on the selected price. The analytic minimum
is only a benchmark. The algorithm minimizes the measured trial prices. -/
noncomputable section
namespace JointRanks
open Finset
variable {m : ℕ} [NeZero m] {Ω : Type} [Fintype Ω]

def limitCost (m d : ℕ) :=
  allowance ((initial m d:ℝ)+1) (cutoff m) (d-initial m d:ℕ) / 4

def benchmark (m : ℕ) (L : ℝ) (i : Fin m) :=
  mass i + m * V L / mass i

theorem displayed_bound (b : Ω → Equiv.Perm (Fin m)) (p : Ω → ℝ) (d : ℕ)
    (hd : 0 < d) (hm : d ≤ m) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) :
    (tableRule b p d).1 ≤
      univ.inf' univ_nonempty (benchmark m (limitCost m d)) +
        3 + (m:ℝ)^2 * Real.log m / ((m^3:ℕ):ℝ) + m * omitCost m (cutoff m) := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (benchmark m (limitCost m d))
  rw [hi]
  apply ((table_guarantee b p d hd hm hp hs).2.2.1 i).trans
  have hm' : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  unfold finiteBound benchmark limitCost
  rw [Nat.add_sub_of_le (schedule hd hm).2.1.le]
  rw [mul_add,mul_add,mul_add,mul_add,mul_div_cancel₀ _ hm',mul_div_cancel₀ _ hm']
  exact le_of_eq (by ring)

#print axioms displayed_bound
end JointRanks
