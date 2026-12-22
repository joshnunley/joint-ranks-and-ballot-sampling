import ProbeCount
import ChebPoly
import KernelBounds
import DegreeRate

/-! The kernels of degree q and 2q at one point, and the size of the estimates for them. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real

/-- The kernel of degree 2q is a square of the smaller kernel up to one scale. -/
theorem kernel_pair {q : ℕ} (hq : 0 < q) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    0 ≤ kernel (2*q) x ∧ kernel (2*q) x ≤ 2*(kernel q x/2) ∧
      kernel q x/2 ≤ 2*(1/((2*q:ℕ):ℝ)^2/x) ∧
      (kernel q x/2)^2 = 1/((2*q:ℕ):ℝ)^2/x*(2*(kernel q x/2)-kernel (2*q) x) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have h : sin (arcsin √x)^2 = x := by
    rw [sin_arcsin (by linarith [Real.sqrt_nonneg x]) (Real.sqrt_le_one.mpr h1),sq_sqrt h0.le]
  have e1 := sine q (arcsin √x)
  have e2 := sine (2*q) (arcsin √x)
  rw [h] at e1 e2
  set b := (q:ℝ)*arcsin √x with hb
  have e3 : ((2*q:ℕ):ℝ)*arcsin √x = 2*b := by rw [hb]; push_cast; ring
  rw [e3,sin_two_mul] at e2
  have h2 := sin_sq_add_cos_sq b
  set s := sin b^2 with hs
  have hc : cos b^2 = 1-s := by linarith
  have hs0 : 0 ≤ s := sq_nonneg _
  have hs1 : s ≤ 1 := by linarith [sq_nonneg (cos b)]
  have k1 : kernel q x = s/(q^2*x) := by unfold kernel; rw [← e1]; field_simp
  have k2 : kernel (2*q) x = 4*s*(1-s)/((2*q:ℕ)^2*x) := by
    unfold kernel
    rw [show 4*s*(1-s) = f (2*q) x*x by rw [e2,mul_pow,mul_pow,hc]; ring]
    field_simp
  rw [k1,k2]
  push_cast
  refine ⟨by have : 0 ≤ 1-s := by linarith
             positivity,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ (two_ne_zero),div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hs0 hs0) (mul_pos (pow_pos hq' 2) h0).le]
  · have e : 2*(1/(2*(q:ℝ))^2/x) = 1/(q^2*x)/2 := by field_simp
    rw [e]; gcongr
  · field_simp; ring

theorem bern_closed {n v : ℕ} (hv0 : 0 < v) (hv : v ≤ n+1) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∑ i ∈ range (n+1), chance n x i*bern n v i = kernel v x := by
  rcases h1.lt_or_eq with h | h
  · exact bern_sum hv0 hv h0 h
  · have c1 : Continuous fun x : ℝ => ∑ i ∈ range (n+1), chance n x i*bern n v i := by
      unfold chance; fun_prop
    have c2 : Continuous fun x : ℝ => kernel v x := by
      unfold kernel f; fun_prop
    have h2 : Filter.Tendsto (fun x : ℝ => ∑ i ∈ range (n+1), chance n x i*bern n v i)
        (nhdsWithin 1 (Set.Iio 1)) (nhds (kernel v 1)) := by
      refine ((c2.tendsto 1).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with z hz
      exact (bern_sum hv0 hv hz.1.le hz.2).symm
    rw [h]
    exact tendsto_nhds_unique ((c1.tendsto 1).mono_left nhdsWithin_le_nhds) h2

/-- Mean of the reciprocal of a binomial count plus one. -/
def inverse (n : ℕ) (x : ℝ) : ℝ := ∑ i ∈ range (n+1), chance n x i*(1/((i:ℝ)+1))

theorem inverse_nonneg {n : ℕ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ inverse n x :=
  sum_nonneg fun i _ => mul_nonneg (chance_nonneg h0 h1 i) (by positivity)

theorem inverse_upper (n : ℕ) {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    inverse n x ≤ 1/(((n:ℝ)+1)*x) := by
  rw [le_div_iff₀ (by positivity)]
  have h2 : inverse n x*(((n:ℝ)+1)*x) = ∑ i ∈ range (n+1), chance (n+1) x (i+1) := by
    unfold inverse
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have a1 := congrArg (Nat.cast : ℕ → ℝ) (Nat.add_one_mul_choose_eq n i)
    push_cast at a1
    have e : n+1-(i+1) = n-i := by omega
    unfold chance
    rw [e]
    have hi : (0:ℝ) < (i:ℝ)+1 := by positivity
    field_simp
    linear_combination x^i*x*(1-x)^(n-i)*a1
  rw [h2]
  have h3 := chance_sum (n+1) x
  rw [sum_range_succ'] at h3
  linarith [chance_nonneg (N:=n+1) h0.le h1 0]

theorem chance_first (n : ℕ) (x : ℝ) : ∑ i ∈ range (n+1), chance n x i*((i:ℝ)+1) = n*x+1 := by
  induction n with
  | zero => simp [chance]
  | succ n ih =>
    rw [chance_mean n x fun i => (i:ℝ)+1,ih]
    have h : ∑ i ∈ range (n+1), chance n x i*(((i+1:ℕ):ℝ)+1) = n*x+1+1 := by
      have h2 (i : ℕ) : chance n x i*(((i+1:ℕ):ℝ)+1) = chance n x i*((i:ℝ)+1)+chance n x i := by
        push_cast; ring
      simp only [h2]
      rw [sum_add_distrib,ih,chance_sum]
    rw [h]; push_cast; ring

theorem inverse_lower (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 ≤ inverse n x*(n*x+1) := by
  have h2 := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (n+1)) (r:=fun i => chance n x i)
    (f:=fun i => chance n x i*(1/((i:ℝ)+1))) (g:=fun i => chance n x i*((i:ℝ)+1))
    (fun i _ => mul_nonneg (chance_nonneg h0 h1 i) (by positivity))
    (fun i _ => mul_nonneg (chance_nonneg h0 h1 i) (by positivity))
    (fun i _ => le_of_eq (by have : (0:ℝ) < (i:ℝ)+1 := by positivity
                             field_simp))
  rw [chance_sum,chance_first,one_pow] at h2
  exact h2

/-- The smaller kernel is at most a multiple of the mean size of its estimates. -/
theorem kernel_inverse {n q : ℕ} (hq : 0 < q) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    kernel q x/2 ≤ (1+n/(q:ℝ)^2)/2*inverse n x := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨k0,k1,k2,_⟩ := kernel_bounds hq h0 h1
  have h2 := inverse_lower n h0 h1
  have h3 : kernel q x*(n*x+1) ≤ 1+n/(q:ℝ)^2 := by
    have h4 : kernel q x*(n*x) ≤ n/(q:ℝ)^2 := by
      rw [le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg (α:=ℝ) n)
      linarith
    linarith
  have h5 := inverse_nonneg (n:=n) h0 h1
  have h6 := mul_le_mul_of_nonneg_left h2 k0
  have h7 := mul_le_mul_of_nonneg_right h3 h5
  linarith

theorem cost_half {n v : ℝ} (hn : 0 < n) (h0 : 0 ≤ v) (hv : v ≤ n) : cost n (v/2) ≤ cost n v/4 := by
  rcases h0.eq_or_lt with h | h
  · rw [← h,zero_div,cost_zero,zero_div]
  have h1 := rate_square (x:=v/2/n) (y:=v/n) (by positivity) (by gcongr; linarith)
    ((div_le_one hn).mpr hv)
  unfold cost
  have h2 : rate (v/2/n)*(v/n)^2 ≤ rate (v/n)/4*(v/n)^2 := by
    refine h1.trans_eq ?_
    field_simp; norm_num
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  have := mul_le_mul_of_nonneg_left h3 hn.le
  linarith

#print axioms JointRanks.Degree.kernel_pair
#print axioms JointRanks.Degree.kernel_inverse
end JointRanks.Degree
