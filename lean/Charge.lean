import Observations
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-! A rank charge is a function of a fixed tuple of positions multiplied by
a polynomial in an additive summary. The same argument works if the
contribution at each position also depends on the fixed tuple. -/
noncomputable section
open Finset
namespace JointRanks
variable {Ω R C : Type*} [Fintype Ω] [Fintype C] (b : Ω → R ≃ C) (p q : Ω → ℝ)
variable {d : ℕ} (h : sameTables b p q d)

include h in
theorem power_visible (n : ℕ) {I : Type*} [Fintype I]
    (budget : Fintype.card I + n ≤ d) (r : I → R) (F : (I → C) → ℝ)
    (S : Finset R) (g : (I → C) → R → C → ℝ) :
    (∑ ω, p ω * (F (b ω ∘ r) * (∑ t ∈ S, g (b ω ∘ r) t (b ω t))^n)) =
     ∑ ω, q ω * (F (b ω ∘ r) * (∑ t ∈ S, g (b ω ∘ r) t (b ω t))^n) := by
  classical
  induction n generalizing I with
  | zero => simpa using observable b p q h (by simpa using budget) r F
  | succ n ih =>
    simp_rw [pow_succ', ← mul_assoc]
    have expand (w : Ω → ℝ) (ω : Ω) :
        w ω * F (b ω ∘ r) * (∑ t ∈ S, g (b ω ∘ r) t (b ω t)) *
          (∑ t ∈ S, g (b ω ∘ r) t (b ω t))^n =
        ∑ t ∈ S, w ω * (F (b ω ∘ r) * g (b ω ∘ r) t (b ω t) *
          (∑ u ∈ S, g (b ω ∘ r) u (b ω u))^n) := by
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    simp_rw [expand]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro t _
    have hb : Fintype.card (I ⊕ Unit) + n ≤ d := by simp; omega
    exact ih hb (Sum.elim r (fun _ => t))
      (fun a => F (a ∘ Sum.inl) * g (a ∘ Sum.inl) t (a (.inr ())))
      (fun a => g (a ∘ Sum.inl))

/- The tuple contains the r initial positions and the distinguished rank j.
Allow arbitrary coefficients depending on this tuple, including zero when
the designated name is not at j. The polynomial has degree at most s-1. -/
include h in
theorem charge_visible {r s : ℕ} (budget : r+s ≤ d)
    (pos : Fin (r+1) → R) (A : ℕ → (Fin (r+1) → C) → ℝ)
    (S : Finset R) (g : (Fin (r+1) → C) → R → C → ℝ) :
    (∑ ω, p ω * ∑ n ∈ range s, A n (b ω ∘ pos) *
      (∑ t ∈ S, g (b ω ∘ pos) t (b ω t))^n) =
    ∑ ω, q ω * ∑ n ∈ range s, A n (b ω ∘ pos) *
      (∑ t ∈ S, g (b ω ∘ pos) t (b ω t))^n := by
  simp_rw [mul_sum]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  have hns := mem_range.mp hn
  exact power_visible b p q h n (by rw [Fintype.card_fin]; omega) pos (A n) S g

#print axioms power_visible
#print axioms charge_visible
end JointRanks
