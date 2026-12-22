import ChebPoly
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! Size of the coefficients of the kernel in the binomial basis. Average over
roots of unity on the circle through the mode of the binomial law. -/
noncomputable section
namespace JointRanks.Degree
open Finset Polynomial Real

/-- A coefficient is bounded by the mean modulus over M points of a circle. -/
theorem coeff_circle (Q : ℝ[X]) {M : ℕ} (hQ : Q.natDegree < M) (j : ℕ) (hj : j < M) (ρ : ℝ) :
    (M:ℝ)*(|Q.coeff j| * |ρ|^j) ≤ ∑ t ∈ range M,
      ‖Q.eval₂ Complex.ofRealHom (ρ*Complex.exp (2*π*Complex.I/M)^t)‖ := by
  have hM : M ≠ 0 := by omega
  set ζ := Complex.exp (2*π*Complex.I/M) with hζ
  have hp : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hζ1 : ‖ζ‖ = 1 := hp.norm'_eq_one hM
  have key : ∑ t ∈ range M, Q.eval₂ Complex.ofRealHom (ρ*ζ^t) * ((ζ^t)⁻¹)^j =
      M*((Q.coeff j:ℂ)*(ρ:ℂ)^j) := by
    simp only [eval₂_eq_sum_range' _ hQ,sum_mul]
    rw [sum_comm,sum_eq_single j]
    · rw [sum_congr rfl (g:=fun _ => (Q.coeff j:ℂ)*(ρ:ℂ)^j) fun t _ => ?_]
      · simp
      · have : (ζ^t)^j ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hζ0)
        rw [mul_pow,inv_pow]
        simp only [Complex.ofRealHom_eq_coe]
        field_simp
    · intro k hk hkj
      have hk := mem_range.mp hk
      set z := ζ^k*(ζ^j)⁻¹ with hz
      have hz1 : z ≠ 1 := by
        intro h
        rw [hz,mul_inv_eq_one₀ (pow_ne_zero _ hζ0)] at h
        exact hkj (hp.pow_inj hk hj h)
      have hzM : z^M = 1 := by
        rw [hz,mul_pow,inv_pow,← pow_mul,← pow_mul,mul_comm k,mul_comm j,pow_mul,pow_mul,hp.pow_eq_one]
        simp
      have hs : ∑ t ∈ range M, z^t = 0 := by rw [geom_sum_eq hz1,hzM,sub_self,zero_div]
      calc _ = ∑ t ∈ range M, (Q.coeff k:ℂ)*(ρ:ℂ)^k*z^t := sum_congr rfl fun t _ => by
            simp only [Complex.ofRealHom_eq_coe]
            rw [hz,mul_pow,mul_pow,inv_pow,inv_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm k t,
              mul_comm j t]
            ring
        _ = 0 := by rw [← mul_sum,hs,mul_zero]
    · intro h; exact absurd (mem_range.mpr hj) h
  have h1 := norm_sum_le (range M) fun t => Q.eval₂ Complex.ofRealHom (ρ*ζ^t) * ((ζ^t)⁻¹)^j
  rw [key] at h1
  have e1 : ‖(M:ℂ)*((Q.coeff j:ℂ)*(ρ:ℂ)^j)‖ = (M:ℝ)*(|Q.coeff j| * |ρ|^j) := by
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Complex.norm_real]
    simp
  rw [e1] at h1
  refine h1.trans (le_of_eq (sum_congr rfl fun t _ => ?_))
  rw [norm_mul,norm_pow,norm_inv,norm_pow,hζ1]
  simp

/-- Modulus of the lifted polynomial on the circle of radius r². -/
theorem lifted_norm {N v : ℕ} {r : ℝ} (hr : 0 < r) {α : ℝ} (hα : 0 ≤ sin α) :
    ‖(lifted N v).eval₂ Complex.ofRealHom ((r*Complex.exp (α*Complex.I))^2)‖ ≤
      (1+r^2)^(N-v)*(1+r^2)^v*(√(1-(2*r/(1+r^2)*sin α)^2)^(N-v)*(1+2*r/(1+r^2)*sin α)^v) := by
  set w : ℂ := r*Complex.exp (α*Complex.I) with hw
  have hD : 0 < 1+r^2 := by positivity
  set s := 2*r/(1+r^2)*sin α with hs
  have hs0 : 0 ≤ s := by positivity
  have ew : w = ((r*cos α:ℝ):ℂ) + ((r*sin α:ℝ):ℂ)*Complex.I := by
    rw [hw,Complex.exp_mul_I]; push_cast; ring
  have hsq (a b : ℝ) : ‖(a:ℂ)+b*Complex.I‖^2 = a^2+b^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_add_mul_I]
  have hI := Complex.I_sq
  have sc := sin_sq_add_cos_sq α
  have n1 : ‖1+Complex.I*w‖^2 = (1+r^2)*(1-s) := by
    have e : 1+Complex.I*w = ((1-r*sin α:ℝ):ℂ) + ((r*cos α:ℝ):ℂ)*Complex.I := by
      rw [ew]; push_cast; linear_combination (r*Complex.sin α)*hI
    rw [e,hsq,hs]
    field_simp
    linear_combination r^2*sc
  have n2 : ‖1-Complex.I*w‖^2 = (1+r^2)*(1+s) := by
    have e : 1-Complex.I*w = ((1+r*sin α:ℝ):ℂ) + ((-(r*cos α):ℝ):ℂ)*Complex.I := by
      rw [ew]; push_cast; linear_combination (-(r*Complex.sin α))*hI
    rw [e,hsq,hs]
    field_simp
    linear_combination r^2*sc
  have n3 : ‖1+w^2‖ = (1+r^2)*√(1-s^2) := by
    have e : 1+w^2 = (1+Complex.I*w)*(1-Complex.I*w) := by linear_combination w^2*hI
    have h1 : ‖1+w^2‖^2 = (1+r^2)^2*(1-s^2) := by rw [e,norm_mul,mul_pow,n1,n2]; ring
    have h2 : 0 ≤ 1-s^2 := by
      by_contra h
      have : (1+r^2)^2*(1-s^2) < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.mp h)
      linarith [sq_nonneg ‖1+w^2‖]
    rw [← sqrt_sq (norm_nonneg (1+w^2)),h1,sqrt_mul (by positivity),sqrt_sq hD.le]
  rw [lifted,eval₂_mul,eval₂_pow,eval₂_add,eval₂_one,eval₂_X,turn_complex,norm_mul,norm_pow,n3,mul_pow]
  have n4 : ‖((1+Complex.I*w)^(2*v)+(1-Complex.I*w)^(2*v))/2‖ ≤ ((1+r^2)*(1+s))^v := by
    rw [norm_div]
    have h1 := norm_add_le ((1+Complex.I*w)^(2*v)) ((1-Complex.I*w)^(2*v))
    rw [norm_pow,norm_pow,pow_mul ‖1+Complex.I*w‖,pow_mul ‖1-Complex.I*w‖,n1,n2] at h1
    have h2 : ((1+r^2)*(1-s))^v ≤ ((1+r^2)*(1+s))^v := by
      refine pow_le_pow_left₀ (by rw [← n1]; positivity) ?_ v
      exact mul_le_mul_of_nonneg_left (by linarith) hD.le
    have h3 : ‖(2:ℂ)‖ = 2 := by simp
    rw [h3,div_le_iff₀ (by norm_num)]
    linarith
  calc _ ≤ (1+r^2)^(N-v)*√(1-s^2)^(N-v)*((1+r^2)*(1+s))^v :=
        mul_le_mul_of_nonneg_left n4 (by positivity)
    _ = _ := by rw [mul_pow (1+r^2) (1+s)]; ring

/-- A sum of slowly decaying terms. -/
theorem decay_sum {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∑ i ∈ range n, exp (-(c*i)^2) ≤ 1+2/c := by
  have h1 (i : ℕ) : exp (-(c*i)^2) ≤ 2/(1+c*i)^2 := by
    have h2 := add_one_le_exp ((c*i)^2)
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by positivity),inv_div,div_le_iff₀ (by norm_num)]
    nlinarith [sq_nonneg (c*i-1)]
  have h2 : ∀ n : ℕ, ∑ i ∈ range (n+1), exp (-(c*i)^2) ≤ 1+2/c*(1-1/(1+c*n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      refine (add_le_add ih (h1 _)).trans ?_
      have p1 : 0 < 1+c*n := by positivity
      have p2 : 0 < 1+c*(n+1:ℕ) := by positivity
      have h3 : 2/(1+c*(n+1:ℕ))^2 ≤ 2/c*(1/(1+c*n)-1/(1+c*(n+1:ℕ))) := by
        have e : 1/(1+c*n)-1/(1+c*(n+1:ℕ)) = c/((1+c*n)*(1+c*(n+1:ℕ))) := by
          rw [div_sub_div _ _ p1.ne' p2.ne']; push_cast; ring
        rw [e,show 2/c*(c/((1+c*n)*(1+c*(n+1:ℕ)))) = 2/((1+c*n)*(1+c*(n+1:ℕ))) by field_simp]
        refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
        rw [sq]
        refine mul_le_mul_of_nonneg_right ?_ p2.le
        push_cast; linarith
      linarith
  cases n with
  | zero => simp; positivity
  | succ n =>
    refine (h2 n).trans ?_
    have : 0 ≤ 2/c*(1/(1+c*n)) := by positivity
    linarith

theorem circle_mean {a : ℝ} (ha : 0 < a) {M : ℕ} (hM : 0 < M) :
    ∑ t ∈ range M, exp (-(a*sin (π*t/M)^2)) ≤ 2+2*M/√a := by
  have hM' : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hsa : 0 < √a := sqrt_pos.mpr ha
  set c := 2*√a/M with hc
  have hc0 : 0 < c := by positivity
  have h1 (t : ℕ) (ht : t ∈ range M) : exp (-(a*sin (π*t/M)^2)) ≤
      exp (-(c*t)^2) + exp (-(c*(M-t:ℕ))^2) := by
    have ht := mem_range.mp ht
    have ht' : (t:ℝ) ≤ M := by exact_mod_cast ht.le
    have low {x : ℝ} (hx0 : 0 ≤ x) (hx1 : 2*x ≤ M) (hs : sin (π*t/M) = sin (π*x/M)) :
        exp (-(a*sin (π*t/M)^2)) ≤ exp (-(c*x)^2) := by
      refine exp_le_exp.mpr (neg_le_neg ?_)
      have h2 : 2*x/M ≤ sin (π*x/M) := by
        have := mul_le_sin (x:=π*x/M) (by positivity) (by
          rw [div_le_div_iff₀ hM' (by norm_num)]
          nlinarith [pi_pos])
        calc 2*x/M = 2/π*(π*x/M) := by field_simp
          _ ≤ _ := this
      calc (c*x)^2 = a*(2*x/M)^2 := by
            rw [hc,div_mul_eq_mul_div,div_pow,mul_pow,mul_pow,sq_sqrt ha.le]; ring
        _ ≤ _ := by rw [hs]; gcongr
    rcases le_total (2*(t:ℝ)) M with h | h
    · exact (low (Nat.cast_nonneg t) h rfl).trans (le_add_of_nonneg_right (exp_pos _).le)
    · refine (low (x:=(M-t:ℕ)) (Nat.cast_nonneg _) (by rw [Nat.cast_sub ht.le]; linarith) ?_).trans
        (le_add_of_nonneg_left (exp_pos _).le)
      rw [Nat.cast_sub ht.le,show π*((M:ℝ)-t)/M = π-π*t/M by field_simp,sin_pi_sub]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib]
  have h2 := decay_sum hc0 M
  have h3 : ∑ t ∈ range M, exp (-(c*(M-t:ℕ))^2) ≤ 2/c+1 := by
    have h4 := decay_sum hc0 (M+1)
    have h5 : ∑ t ∈ range M, exp (-(c*(M-t:ℕ))^2) = ∑ t ∈ range M, exp (-(c*(t+1:ℕ))^2) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun t ht => ?_
      have := mem_range.mp ht
      rw [show M-(M-1-t) = t+1 by omega]
    rw [h5]
    rw [sum_range_succ'] at h4
    have := (exp_pos (-(c*(0:ℕ))^2)).le
    exact (le_add_of_nonneg_right this).trans (h4.trans_eq (add_comm _ _))
  have e : 2/c = M/√a := by rw [hc]; field_simp
  calc _ ≤ (1+2/c)+(2/c+1) := add_le_add h2 h3
    _ = _ := by rw [e]; ring

#print axioms JointRanks.Degree.coeff_circle
#print axioms JointRanks.Degree.lifted_norm
#print axioms JointRanks.Degree.circle_mean
end JointRanks.Degree
