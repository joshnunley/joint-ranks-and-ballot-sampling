import Marginal
import KernelBounds

/-! The actual tail charge at a specified position j. The observed tuple
contains the first r names followed by the name at j. -/
noncomputable section
open Finset
namespace JointRanks
variable {C R Ω : Type*} {r s d : ℕ}

def clip (ρ y : ℝ) := min (y/ρ) 1
def factor (ρ y : ℝ) := 4 * clip ρ y * (1 - clip ρ y)
def tail (s : ℕ) (ρ y j S : ℝ) := ρ * (1 - clip ρ y) / j * kernel s (S/j)

def prefixResidual (y : C → ℝ) (v : Fin (r+1) → C) :=
  max (1 - ∑ i : Fin r, y (v i.castSucc)) 0

open Classical in
def rival (s : ℕ) (y : C → ℝ) (a : C) (j : ℝ)
    (pos : Fin (r+1) → R) (middle : Finset R) (B : R ≃ C) :=
  let v := B ∘ pos
  let ρ := prefixResidual y v
  let w := v (Fin.last r)
  if w = a then tail s ρ (y w) j (∑ t ∈ middle, factor ρ (y (B t))) else 0

theorem rival_visible [Fintype Ω] [Fintype C] [Fintype R]
    (b : Ω → R ≃ C) (p q : Ω → ℝ)
    (hd : d ≤ Fintype.card C) (h : exactTables b p q d)
    (hs : 0 < s) (budget : r+s ≤ d)
    (y : C → ℝ) (a : C) (j : ℝ) (pos : Fin (r+1) → R) (middle : Finset R) :
    (∑ ω, p ω * rival s y a j pos middle (b ω)) =
      ∑ ω, q ω * rival s y a j pos middle (b ω) := by
  classical
  let A (i : ℕ) (v : Fin (r+1) → C) :=
    if v (Fin.last r) = a then
      prefixResidual y v * (1 - clip (prefixResidual y v) (y (v (Fin.last r)))) / j *
        ((wave s).coeff i / (s:ℝ)^2) else 0
  let g (v : Fin (r+1) → C) (_ : R) (c : C) := factor (prefixResidual y v) (y c) / j
  have eq (B : R ≃ C) :
      rival s y a j pos middle B =
        ∑ i ∈ range s, A i (B ∘ pos) *
          (∑ t ∈ middle, g (B ∘ pos) t (B t))^i := by
    by_cases ha : (B ∘ pos) (Fin.last r) = a
    · simp only [rival,A,ha,if_true,tail,expansion hs,mul_sum,g]
      rw [show (∑ t ∈ middle, factor (prefixResidual y (B ∘ pos)) (y (B t))) / j =
        ∑ t ∈ middle, factor (prefixResidual y (B ∘ pos)) (y (B t)) / j by
        simp only [div_eq_mul_inv,sum_mul]]
      apply sum_congr rfl
      intro i _
      ring
    · simp only [rival,A,if_neg ha,zero_mul,sum_const_zero]
  simp_rw [eq]
  exact charge_visible b p q (marginal b p q hd h) budget pos A middle g

theorem factor_bounds {ρ x : ℝ} (hr : 0 < ρ) (hx : 0 ≤ x) :
    0 ≤ factor ρ x ∧ factor ρ x ≤ 1 ∧ ρ * factor ρ x ≤ 4*x := by
  have hz : 0 ≤ clip ρ x := le_min (div_nonneg hx hr.le) zero_le_one
  have h1 : clip ρ x ≤ 1 := min_le_right _ _
  have h2 := (le_div_iff₀' hr).mp (show clip ρ x ≤ x/ρ from min_le_left _ _)
  unfold factor
  refine ⟨mul_nonneg (by positivity) (sub_nonneg.mpr h1),?_,?_⟩
  · nlinarith [sq_nonneg (2*clip ρ x-1)]
  · nlinarith [mul_nonneg hr.le (sq_nonneg (clip ρ x))]

#print axioms rival_visible
#print axioms factor_bounds
end JointRanks
