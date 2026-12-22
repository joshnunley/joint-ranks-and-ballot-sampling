import ChebBound
import ModeChance
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Bounds for the coefficients of the kernel in the binomial basis. -/
noncomputable section
namespace JointRanks.Degree
open Finset Polynomial Real

theorem turn_last (v : ℕ) : (turn v).coeff v = (-1)^v := by
  induction v using Nat.twoStepInduction with
  | zero => simp [turn]
  | one => simp [turn,coeff_one]
  | more n ih ik =>
    have e : (turn (n+2)) = C 2*turn (n+1) - C 2*(X*turn (n+1)) - turn n - C 2*(X*turn n) -
        X*(X*turn n) := by
      rw [turn]
      have : (C (2:ℝ)) = 2 := rfl
      rw [this]; ring
    have h1 : (turn (n+1)).coeff (n+2) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((turn_degree _).trans_lt (by omega))
    have h2 : (turn n).coeff (n+2) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((turn_degree _).trans_lt (by omega))
    have h3 : (turn n).coeff (n+1) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((turn_degree _).trans_lt (by omega))
    rw [e]
    simp only [coeff_sub,coeff_C_mul,coeff_X_mul,h1,h2,h3,ih,ik]
    ring

theorem lifted_last {N v : ℕ} (hv : v ≤ N) : |(lifted N v).coeff N| = 1 := by
  have h1 : ((1+X:ℝ[X])^(N-v)).natDegree ≤ N-v := by
    refine natDegree_pow_le.trans ?_
    have : (1+X:ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    calc _ ≤ (N-v)*1 := Nat.mul_le_mul_left _ this
      _ = _ := mul_one _
  have h2 := coeff_mul_add_eq_of_natDegree_le h1 (turn_degree v)
  rw [Nat.sub_add_cancel hv] at h2
  rw [lifted,h2,turn_last,coeff_one_add_X_pow,Nat.choose_self]
  simp

theorem lifted_mean {N n v j : ℕ} (hv : v ≤ n) (hn : n < N) (hj : 0 < j) (hjN : j < N) :
    |(lifted N v).coeff j| * ((j:ℝ)/N)^j*(1-(j:ℝ)/N)^(N-j) ≤
      exp (cost n v)*(2/((N:ℝ)+1)+2/√(2*((N:ℝ)-n)*((j:ℝ)/N)*(1-(j:ℝ)/N))) := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hd : (0:ℝ) < (N:ℝ)-j := sub_pos.mpr (Nat.cast_lt.mpr hjN)
  have hNn : (0:ℝ) < (N:ℝ)-n := sub_pos.mpr (Nat.cast_lt.mpr hn)
  set p := (j:ℝ)/N with hp
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < 1-p := by
    have : 1-p = ((N:ℝ)-j)/N := by rw [hp]; field_simp
    rw [this]; positivity
  set ρ := p/(1-p) with hρ
  have hρ0 : 0 < ρ := by positivity
  set r := √ρ with hr
  have hr0 : 0 < r := sqrt_pos.mpr hρ0
  have hr2 : r^2 = ρ := sq_sqrt hρ0.le
  have h1ρ : 1+ρ = 1/(1-p) := by rw [hρ]; field_simp; ring
  set a := 2*((N:ℝ)-n)*p*(1-p) with ha
  have ha0 : 0 < a := by positivity
  have hw : (2*r/(1+r^2))^2 = 4*p*(1-p) := by
    rw [div_pow,mul_pow,hr2,h1ρ,hρ]; field_simp; ring
  have hc := coeff_circle (lifted N v) (M:=N+1)
    (Nat.lt_succ_of_le (lifted_degree (hv.trans hn.le))) j (by omega) ρ
  have hterm (t : ℕ) (ht : t ∈ range (N+1)) :
      ‖(lifted N v).eval₂ Complex.ofRealHom (ρ*Complex.exp (2*π*Complex.I/(N+1:ℕ))^t)‖ ≤
        (1+ρ)^N*exp (cost n v)*exp (-(a*sin (π*t/(N+1:ℕ))^2)) := by
    have hM : (0:ℝ) < (N+1:ℕ) := by positivity
    have ht' : (t:ℝ) ≤ (N+1:ℕ) := by exact_mod_cast (mem_range.mp ht).le
    set α := π*t/(N+1:ℕ) with hα
    have hs : 0 ≤ sin α := by
      refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
      rw [hα,div_le_iff₀ hM]
      exact mul_le_mul_of_nonneg_left ht' pi_pos.le
    have e : ((ρ:ℂ)*Complex.exp (2*π*Complex.I/(N+1:ℕ))^t) = ((r:ℂ)*Complex.exp (α*Complex.I))^2 := by
      rw [mul_pow,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← hr2,hα]
      push_cast
      congr 2
      ring
    rw [e]
    refine (lifted_norm (N:=N) (v:=v) hr0 hs).trans ?_
    have hw0 : 0 ≤ 2*r/(1+r^2)*sin α := by positivity
    have hw1 : 2*r/(1+r^2)*sin α ≤ 1 := by
      have : 2*r/(1+r^2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (r-1)]
      calc _ ≤ 1*1 := mul_le_mul this (sin_le_one α) hs zero_le_one
        _ = 1 := one_mul 1
    have h2 := circle_decay hv hn.le hw0 hw1
    have h3 : ((N:ℝ)-n)/2*(2*r/(1+r^2)*sin α)^2 = a*sin α^2 := by
      rw [mul_pow,hw,ha]; ring
    rw [h3,hr2] at h2
    rw [← pow_add,Nat.sub_add_cancel (hv.trans hn.le),hr2,mul_assoc ((1+ρ)^N)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 := hc.trans (sum_le_sum hterm)
  rw [← mul_sum] at h4
  have h5 := circle_mean ha0 (M:=N+1) (Nat.succ_pos N)
  have h6 := h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have hM : (0:ℝ) < (N:ℝ)+1 := by positivity
  rw [abs_of_pos hρ0] at h6
  have h7 : |(lifted N v).coeff j| * ρ^j ≤ (1+ρ)^N*(exp (cost n v)*(2/((N:ℝ)+1)+2/√a)) := by
    refine le_of_mul_le_mul_left ?_ hM
    push_cast at h6
    refine h6.trans_eq ?_
    field_simp
  have h8 : p^j*(1-p)^(N-j) = ρ^j*(1-p)^N := by
    have e : (1-p)^N = (1-p)^j*(1-p)^(N-j) := by rw [← pow_add,Nat.add_sub_of_le hjN.le]
    have e' : ρ*(1-p) = p := div_mul_cancel₀ _ hq0.ne'
    rw [e,← mul_assoc,← mul_pow,e']
  calc _ = (|(lifted N v).coeff j| * ρ^j)*(1-p)^N := by rw [mul_assoc,h8,mul_assoc]
    _ ≤ (1+ρ)^N*(exp (cost n v)*(2/((N:ℝ)+1)+2/√a))*(1-p)^N :=
        mul_le_mul_of_nonneg_right h7 (by positivity)
    _ = ((1+ρ)*(1-p))^N*(exp (cost n v)*(2/((N:ℝ)+1)+2/√a)) := by rw [mul_pow]; ring
    _ = _ := by
        rw [h1ρ,one_div,inv_mul_cancel₀ hq0.ne',one_pow,one_mul]

/-- Every relative coefficient is at most a constant times exp (F n v). -/
theorem lifted_bound {N n v j : ℕ} (hv : v ≤ n) (hn : n < N) (hj : 0 < j) (hjN : j ≤ N) :
    |(lifted N v).coeff j| ≤
      (8+16*√((N:ℝ)/((N:ℝ)-n)))*exp (cost n v)*(N.choose j) := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNn : (0:ℝ) < (N:ℝ)-n := sub_pos.mpr (Nat.cast_lt.mpr hn)
  have hF : 1 ≤ exp (cost n v) := by
    have := circle_weight hv le_rfl zero_le_one
    simpa using this
  rcases hjN.eq_or_lt with h | h
  · subst h
    rw [lifted_last (hv.trans hn.le),Nat.choose_self,Nat.cast_one,mul_one]
    have := sqrt_nonneg ((j:ℝ)/((j:ℝ)-n))
    nlinarith
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have h1 := lifted_mean hv hn hj h
  have h2 := mode_low hj h
  set p := (j:ℝ)/N with hp
  have hd : (0:ℝ) < (N:ℝ)-j := sub_pos.mpr (Nat.cast_lt.mpr h)
  have hp0 : 0 < p := by positivity
  have hq0 : 0 < 1-p := by
    have : 1-p = ((N:ℝ)-j)/N := by rw [hp]; field_simp
    rw [this]; positivity
  set σ := √((N:ℝ)*p*(1-p)) with hσ
  have hσ0 : 0 < σ := by positivity
  have e1 : σ*(2/((N:ℝ)+1)) ≤ 1 := by
    have h3 : σ ≤ ((N:ℝ)+1)/2 := by
      rw [hσ]
      refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
      have : p*(1-p) ≤ 1/4 := by nlinarith [sq_nonneg (p-1/2)]
      nlinarith [sq_nonneg ((N:ℝ)-1)]
    rw [mul_div_assoc',div_le_one (by positivity)]
    linarith
  have e2 : σ*(2/√(2*((N:ℝ)-n)*p*(1-p))) ≤ 2*√((N:ℝ)/((N:ℝ)-n)) := by
    have h3 : √(2*((N:ℝ)-n)*p*(1-p)) = √2*√((N:ℝ)-n)*√(p*(1-p)) := by
      rw [← sqrt_mul (by norm_num),← sqrt_mul (by positivity)]; congr 1; ring
    have h4 : σ = √N*√(p*(1-p)) := by
      rw [hσ,← sqrt_mul hN.le]; congr 1; ring
    have h5 : 0 < √(p*(1-p)) := sqrt_pos.mpr (mul_pos hp0 hq0)
    have h6 : 0 < √((N:ℝ)-n) := sqrt_pos.mpr hNn
    have h7 : 1 ≤ √(2:ℝ) := one_le_sqrt.mpr (by norm_num)
    rw [h3,h4,sqrt_div hN.le]
    have e : √N*√(p*(1-p))*(2/(√2*√((N:ℝ)-n)*√(p*(1-p)))) = 2*(√N/√((N:ℝ)-n))/√2 := by
      field_simp
    rw [e]
    exact div_le_self (by positivity) h7
  have hc : 0 ≤ |(lifted N v).coeff j| := abs_nonneg _
  calc |(lifted N v).coeff j| = |(lifted N v).coeff j| * 1 := (mul_one _).symm
    _ ≤ |(lifted N v).coeff j| * (8*σ*chance N p j) := mul_le_mul_of_nonneg_left h2 hc
    _ = 8*σ*(N.choose j)*(|(lifted N v).coeff j| * p^j*(1-p)^(N-j)) := by unfold chance; ring
    _ ≤ 8*σ*(N.choose j)*(exp (cost n v)*(2/((N:ℝ)+1)+2/√(2*((N:ℝ)-n)*p*(1-p)))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 8*(σ*(2/((N:ℝ)+1))+σ*(2/√(2*((N:ℝ)-n)*p*(1-p))))*(exp (cost n v)*(N.choose j)) := by ring
    _ ≤ 8*(1+2*√((N:ℝ)/((N:ℝ)-n)))*(exp (cost n v)*(N.choose j)) := by gcongr
    _ = _ := by ring

/-- The coefficients of the kernel decrease like 1/(i+1). -/
theorem bern_bound {n n₀ v i : ℕ} (hv0 : 0 < v) (hv : v ≤ n₀) (hn : n₀ ≤ n) (hi : i ≤ n) :
    |bern n v i| ≤ ((n:ℝ)+1)/((i:ℝ)+1)*
      ((9+16*√(((n:ℝ)+1)/((n:ℝ)+1-n₀)))*exp (cost n₀ v)/(2*(v:ℝ)^2)) := by
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr hv0
  have h1 := lifted_bound (N:=n+1) hv (Nat.lt_succ_of_le hn) (Nat.succ_pos i) (Nat.succ_le_succ hi)
  have hF : 1 ≤ exp (cost n₀ v) := by
    have := circle_weight hv le_rfl zero_le_one
    simpa using this
  have hc : (0:ℝ) < n.choose i := Nat.cast_pos.mpr (Nat.choose_pos hi)
  have hC : ((n+1).choose (i+1):ℝ) = ((n:ℝ)+1)/((i:ℝ)+1)*n.choose i := by
    have := Nat.add_one_mul_choose_eq n i
    have : ((n:ℝ)+1)*n.choose i = (n+1).choose (i+1)*((i:ℝ)+1) := by exact_mod_cast this
    field_simp
    linarith
  push_cast at h1
  set K := 8+16*√(((n:ℝ)+1)/((n:ℝ)+1-n₀)) with hK
  have hK9 : 9+16*√(((n:ℝ)+1)/((n:ℝ)+1-n₀)) = K+1 := by rw [hK]; ring
  rw [hK9]
  unfold bern
  rw [abs_div,abs_of_pos (a:=2*(v:ℝ)^2*(n.choose i)) (by positivity),div_le_iff₀ (by positivity)]
  have hC0 : (0:ℝ) ≤ (n+1).choose (i+1) := Nat.cast_nonneg _
  calc _ ≤ |((n+1).choose (i+1):ℝ)| + |(lifted (n+1) v).coeff (i+1)| := abs_sub _ _
    _ ≤ (n+1).choose (i+1) + K*exp (cost n₀ v)*(n+1).choose (i+1) := by
        rw [abs_of_nonneg hC0]; exact add_le_add le_rfl h1
    _ ≤ (K+1)*exp (cost n₀ v)*(n+1).choose (i+1) := by nlinarith
    _ = _ := by rw [hC]; field_simp

#print axioms JointRanks.Degree.bern_bound
end JointRanks.Degree
