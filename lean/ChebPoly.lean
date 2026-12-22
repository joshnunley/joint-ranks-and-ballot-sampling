import DegreeCost
import KernelPolynomial
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Norm

/-! The kernel polynomial in the binomial basis. The numbers `bern n v i` give an
unbiased estimate of the kernel from a binomial count of n trials. -/
noncomputable section
namespace JointRanks.Degree
open Finset Polynomial Real

/-- Homogeneous form of cos (2 v φ) in sin² and cos². -/
def turn : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1 - X
  | n+2 => (C 2 - C 2 * X) * turn (n+1) - (1+X)^2 * turn n

theorem turn_degree (v : ℕ) : (turn v).natDegree ≤ v := by
  induction v using Nat.twoStepInduction with
  | zero => simp [turn]
  | one => exact (natDegree_sub_le _ _).trans (by simp)
  | more n ih ik =>
    rw [turn]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have : (C (2:ℝ) - C 2 * X).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
      omega
    · refine natDegree_mul_le.trans ?_
      have : ((1+X:ℝ[X])^2).natDegree ≤ 2 := by
        refine natDegree_pow_le.trans ?_
        have : (1+X:ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
        omega
      omega

theorem turn_complex (v : ℕ) (w : ℂ) : (turn v).eval₂ Complex.ofRealHom (w^2) =
    ((1+Complex.I*w)^(2*v)+(1-Complex.I*w)^(2*v))/2 := by
  have hI : Complex.I^2 = -1 := Complex.I_sq
  induction v using Nat.twoStepInduction with
  | zero => simp [turn]
  | one =>
    simp only [turn,eval₂_sub,eval₂_one,eval₂_X]
    linear_combination (-w^2)*hI
  | more n ih ik =>
    simp only [turn,eval₂_sub,eval₂_mul,eval₂_pow,eval₂_add,eval₂_one,eval₂_X,ih,ik,eval₂_C]
    have e1 : Complex.ofRealHom 2 = 2 := by simp
    rw [e1]
    have h1 : (1+Complex.I*w)^2 = 1+2*Complex.I*w-w^2 := by linear_combination w^2*hI
    have h2 : (1-Complex.I*w)^2 = 1-2*Complex.I*w-w^2 := by linear_combination w^2*hI
    rw [pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,pow_mul,h1,h2,pow_succ (1+2*Complex.I*w-w^2) (n+1),
      pow_succ (1+2*Complex.I*w-w^2) n,pow_succ (1-2*Complex.I*w-w^2) (n+1),
      pow_succ (1-2*Complex.I*w-w^2) n]
    linear_combination (-4*w^2*((1+2*Complex.I*w-w^2)^n+(1-2*Complex.I*w-w^2)^n)/2)*hI

theorem turn_real (v : ℕ) {x : ℝ} (hx : x ≠ 1) :
    (1-x)^v*(turn v).eval (x/(1-x)) = 1-2*x*f v x := by
  have h : 1-x ≠ 0 := sub_ne_zero.mpr hx.symm
  induction v using Nat.twoStepInduction with
  | zero => simp [turn]
  | one =>
    simp only [turn,eval_sub,eval_one,eval_X,f_one]
    field_simp; ring
  | more n ih ik =>
    rw [recur,turn]
    simp only [eval_sub,eval_mul,eval_pow,eval_add,eval_one,eval_X,eval_C]
    have e1 : (1-x)^(n+2)*((2-2*(x/(1-x)))*(turn (n+1)).eval (x/(1-x)) -
        (1+x/(1-x))^2*(turn n).eval (x/(1-x))) =
        (2-4*x)*((1-x)^(n+1)*(turn (n+1)).eval (x/(1-x))) -
          (1-x)^n*(turn n).eval (x/(1-x)) := by field_simp; ring
    rw [e1,ih,ik]
    ring

/-- The same polynomial written with N trials. -/
def lifted (N v : ℕ) : ℝ[X] := (1+X)^(N-v)*turn v

theorem lifted_degree {N v : ℕ} (hv : v ≤ N) : (lifted N v).natDegree ≤ N := by
  refine natDegree_mul_le.trans ?_
  have h1 : ((1+X:ℝ[X])^(N-v)).natDegree ≤ N-v := by
    refine natDegree_pow_le.trans ?_
    have : (1+X:ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    calc _ ≤ (N-v)*1 := Nat.mul_le_mul_left _ this
      _ = _ := mul_one _
  have := turn_degree v
  omega

theorem lifted_sum {N v : ℕ} (hv : v ≤ N) {x : ℝ} (hx : x ≠ 1) :
    ∑ j ∈ range (N+1), (lifted N v).coeff j*x^j*(1-x)^(N-j) = 1-2*x*f v x := by
  have h : 1-x ≠ 0 := sub_ne_zero.mpr hx.symm
  have h1 : (1-x)^N*(lifted N v).eval (x/(1-x)) = 1-2*x*f v x := by
    rw [← turn_real v hx,lifted,eval_mul,eval_pow,eval_add,eval_one,eval_X]
    have : 1+x/(1-x) = 1/(1-x) := by field_simp; ring
    rw [this,one_div,inv_pow,← mul_assoc]
    congr 1
    rw [mul_inv_eq_iff_eq_mul₀ (by positivity),← pow_add,Nat.add_sub_of_le hv]
  rw [← h1,eval_eq_sum_range' (Nat.lt_succ_of_le (lifted_degree hv)),mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [div_pow]
  field_simp
  rw [mul_assoc _ ((1-x)^(N-j)),← pow_add,Nat.sub_add_cancel hj]

theorem turn_first (v : ℕ) : (turn v).coeff 0 = 1 ∧ (turn v).coeff 1 = v-2*(v:ℝ)^2 := by
  induction v using Nat.twoStepInduction with
  | zero => simp [turn,coeff_one]
  | one => simp [turn,coeff_one]; norm_num
  | more n ih ik =>
    have e : (turn (n+2)) = C 2*turn (n+1) - C 2*(X*turn (n+1)) - turn n - C 2*(X*turn n) -
        X*(X*turn n) := by
      rw [turn]
      have : (C (2:ℝ)) = 2 := rfl
      rw [this]; ring
    rw [e]
    constructor
    · simp [ih.1,ik.1]; norm_num
    · simp only [coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero,ih.1,ih.2,ik.1,ik.2]
      push_cast; ring

theorem lifted_first {N v : ℕ} (hv : v ≤ N) :
    (lifted N v).coeff 0 = 1 ∧ (lifted N v).coeff 1 = N-2*(v:ℝ)^2 := by
  obtain ⟨h0,h1⟩ := turn_first v
  have e0 : ((1+X:ℝ[X])^(N-v)).coeff 0 = 1 := by rw [coeff_one_add_X_pow]; simp
  have e1 : ((1+X:ℝ[X])^(N-v)).coeff 1 = (N:ℝ)-v := by
    rw [coeff_one_add_X_pow,Nat.choose_one_right,Nat.cast_sub hv]
  constructor
  · rw [lifted,mul_coeff_zero,e0,h0,one_mul]
  · rw [lifted,coeff_mul]
    simp only [Nat.antidiagonal_succ,Nat.antidiagonal_zero,map_singleton,sum_cons,sum_singleton]
    simp only [Function.Embedding.prodMap,Function.Embedding.coeFn_mk,Prod.map,
      Function.Embedding.refl_apply,Nat.succ_eq_add_one,zero_add]
    rw [e0,e1,h0,h1]; ring

/-- Coefficients of the kernel in the binomial basis of degree n. -/
def bern (n v i : ℕ) : ℝ :=
  (((n+1).choose (i+1):ℝ)-(lifted (n+1) v).coeff (i+1))/(2*(v:ℝ)^2*(n.choose i))

theorem bern_sum {n v : ℕ} (hv0 : 0 < v) (hv : v ≤ n+1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∑ i ∈ range (n+1), (n.choose i:ℝ)*x^i*(1-x)^(n-i)*bern n v i = kernel v x := by
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr hv0
  rcases h0.eq_or_lt with h | h
  · rw [← h,sum_eq_single 0]
    · have := (lifted_first (N:=n+1) hv).2
      unfold bern kernel
      rw [zero_add,this,origin]
      simp only [Nat.choose_zero_right,Nat.choose_one_right,Nat.cast_one,Nat.cast_add]
      field_simp; ring
    · intro i _ hi
      rw [zero_pow hi]; ring
    · intro hi; exact absurd (mem_range.mpr (Nat.succ_pos n)) hi
  · refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero h.ne') (pow_pos hv' 2).ne') ?_
    have e1 : (2*x*(v:ℝ)^2)*kernel v x = 1-(1-2*x*f v x) := by unfold kernel; field_simp; ring
    rw [e1]
    have e2 : (1:ℝ) = ∑ j ∈ range (n+1+1), ((n+1).choose j:ℝ)*x^j*(1-x)^(n+1-j) := by
      have := add_pow x (1-x) (n+1)
      rw [add_sub_cancel,one_pow] at this
      exact this.trans (sum_congr rfl fun j _ => by ring)
    have e4 : 1-(1-2*x*f v x) = ∑ j ∈ range (n+1+1), (((n+1).choose j:ℝ)*x^j*(1-x)^(n+1-j) -
        (lifted (n+1) v).coeff j*x^j*(1-x)^(n+1-j)) := by
      rw [sum_sub_distrib,← e2,lifted_sum hv h1.ne]
    rw [e4,sum_range_succ' _ (n+1),mul_sum]
    have e3 := (lifted_first (N:=n+1) hv).1
    simp only [e3,Nat.choose_zero_right,Nat.cast_one,sub_self,add_zero]
    refine sum_congr rfl fun i hi => ?_
    have hi : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hc : (0:ℝ) < n.choose i := Nat.cast_pos.mpr (Nat.choose_pos hi)
    unfold bern
    rw [Nat.add_sub_add_right]
    field_simp
    ring

#print axioms JointRanks.Degree.bern_sum
#print axioms JointRanks.Degree.turn_complex
end JointRanks.Degree
