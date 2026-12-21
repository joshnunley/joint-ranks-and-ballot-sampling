import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A real polynomial realization of the normalized Fejér kernel.
Avoid division at p = 0 by recurring on the unnormalized polynomial. -/
noncomputable section
open Finset Polynomial Real
namespace JointRanks

def wave : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 1
  | n+2 => C 2 + (C 2 - C 4 * X) * wave (n+1) - wave n

def f (n : ℕ) (p : ℝ) := (wave n).eval p
def kernel (n : ℕ) (p : ℝ) := f n p / (n:ℝ)^2

theorem wave_degree (n : ℕ) : (wave (n+1)).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [wave]
  | one =>
    rw [wave]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp [wave]))
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_mul_le.trans ?_
    have h : (C (2:ℝ) - C 4 * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    simpa [wave] using h
  | more n ih ik =>
    rw [wave]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by omega))
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine natDegree_mul_le.trans ?_
    have h : (C (2:ℝ) - C 4 * X).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
    omega

theorem expansion {n : ℕ} (hn : 0 < n) (p : ℝ) :
    kernel n p = ∑ i ∈ range n, (wave n).coeff i / (n:ℝ)^2 * p^i := by
  have h : (wave n).natDegree < n := by
    cases n with
    | zero => omega
    | succ n => exact Nat.lt_succ_of_le (wave_degree n)
  rw [kernel,f,eval_eq_sum_range' h,div_eq_mul_inv,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

@[simp] theorem f_zero (p : ℝ) : f 0 p = 0 := by simp [f,wave]
@[simp] theorem f_one (p : ℝ) : f 1 p = 1 := by simp [f,wave]
theorem recur (n : ℕ) (p : ℝ) :
    f (n+2) p = 2 + (2 - 4*p)*f (n+1) p - f n p := by
  simp only [f,wave,eval_sub,eval_add,eval_C,eval_mul,eval_X]

theorem origin (n : ℕ) : f n 0 = (n:ℝ)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ik =>
    rw [recur,ih,ik]
    push_cast
    ring

private theorem identity (x a : ℝ) :
    sin (x+a)^2 = 2*sin a^2 + (2 - 4*sin a^2)*sin x^2 - sin (x-a)^2 := by
  rw [sin_add,sin_sub]
  linear_combination (2*sin x^2) * sin_sq_add_cos_sq a +
    (2*sin a^2) * sin_sq_add_cos_sq x

theorem sine (n : ℕ) (a : ℝ) :
    f n (sin a ^ 2) * sin a ^ 2 = sin ((n:ℝ)*a)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih ik =>
    rw [recur,sub_mul,add_mul,mul_assoc,ih,ik]
    push_cast
    convert (identity (((n:ℝ)+1)*a) a).symm using 1 <;> ring_nf

theorem basics (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ f n p ∧ f n p * p ≤ 1 := by
  have h : sin (arcsin (√p))^2 = p := by
    rw [sin_arcsin (by linarith [Real.sqrt_nonneg p]) (Real.sqrt_le_one.mpr h1),sq_sqrt hp]
  have eq := sine n (arcsin (√p))
  rw [h] at eq
  constructor
  · rcases hp.eq_or_lt with h0|h0
    · rw [← h0,origin]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_left (by rw [eq]; exact sq_nonneg _) h0
  · rw [eq,sin_sq]
    exact sub_le_self _ (sq_nonneg _)

#print axioms wave_degree
#print axioms expansion
#print axioms sine
#print axioms basics
end JointRanks
