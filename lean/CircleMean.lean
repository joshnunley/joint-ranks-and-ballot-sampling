import CircleSum

/-! A weighted sum of coefficients of the tapered patterns, bounded by Parseval's
identity on a circle of any radius. -/
noncomputable section
namespace JointRanks.Circle
open Finset Polynomial

/-- The point t of M points on the circle of radius ρ. -/
def spot (M : ℕ) (ρ : ℝ) (t : ℕ) : ℂ := ρ*Complex.exp (2*Real.pi*Complex.I/M)^t

theorem spot_norm {M : ℕ} (hM : 0 < M) {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℕ) : ‖spot M ρ t‖ = ρ := by
  unfold spot
  rw [norm_mul,norm_pow,(Complex.isPrimitiveRoot_exp M hM.ne').norm'_eq_one hM.ne',one_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hρ,mul_one]

theorem spot_sum {M a b : ℕ} (ha : a < M) (hb : b < M) (ρ : ℝ) :
    ∑ t ∈ range M, spot M ρ t^a*(starRingEnd ℂ) (spot M ρ t)^b =
      if a = b then (M:ℂ)*((ρ^(a+b):ℝ):ℂ) else 0 := by
  have hM : M ≠ 0 := by omega
  set ζ := Complex.exp (2*Real.pi*Complex.I/M) with hζ
  have hp : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM
  have hζ0 : ζ ≠ 0 := Complex.exp_ne_zero _
  have hc : (starRingEnd ℂ) ζ = ζ⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    exact conj_unit (hp.norm'_eq_one hM)
  set y := ζ^a*(ζ^b)⁻¹ with hy
  have h1 (t : ℕ) : spot M ρ t^a*(starRingEnd ℂ) (spot M ρ t)^b = ((ρ^(a+b):ℝ):ℂ)*y^t := by
    unfold spot
    rw [← hζ]
    simp only [map_mul,map_pow,Complex.conj_ofReal]
    rw [hc,hy]
    simp only [mul_pow,inv_pow,← pow_mul]
    push_cast
    rw [mul_comm t a,mul_comm t b]; ring
  simp only [h1]
  rw [← mul_sum]
  split
  · rename_i h
    have : y = 1 := by rw [hy,h]; exact mul_inv_cancel₀ (pow_ne_zero _ hζ0)
    rw [this]; simp; ring
  · rename_i h
    have hy1 : y ≠ 1 := by
      intro h2
      rw [hy,mul_inv_eq_one₀ (pow_ne_zero _ hζ0)] at h2
      exact h (hp.pow_inj ha hb h2)
    have hyM : y^M = 1 := by
      rw [hy,mul_pow,inv_pow,← pow_mul,← pow_mul,mul_comm a,mul_comm b,pow_mul,pow_mul,hp.pow_eq_one]
      simp
    rw [geom_sum_eq hy1,hyM,sub_self,zero_div,mul_zero]

theorem geo_mean {M h : ℕ} (hh : h ≤ M) (ρ : ℝ) :
    ∑ t ∈ range M, ‖ev (geo h) (spot M ρ t)‖^2 = M*∑ a ∈ range h, ρ^(2*a) := by
  have h1 : ((∑ t ∈ range M, ‖ev (geo h) (spot M ρ t)‖^2:ℝ):ℂ) =
      ((M*∑ a ∈ range h, ρ^(2*a):ℝ):ℂ) := by
    rw [Complex.ofReal_sum]
    simp only [norm_conj,ev_geo,map_sum,map_pow,sum_mul_sum]
    rw [sum_comm]
    simp only [sum_comm (s:=range M)]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun a ha => ?_
    have ha' := (mem_range.mp ha).trans_le hh
    rw [sum_congr rfl fun b hb => spot_sum ha' ((mem_range.mp hb).trans_le hh) ρ]
    rw [sum_ite_eq (range h) a,if_pos ha,← two_mul]
    push_cast; rfl
  exact_mod_cast h1

theorem geo_size {h : ℕ} {w : ℂ} {g : ℝ} (hg : ∀ a ≤ h, ‖w‖^a ≤ g) :
    ‖ev (geo h) w‖ ≤ h*g := by
  rw [ev_geo]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _a ∈ range h, g := sum_le_sum fun a ha => by
        rw [norm_pow]; exact hg a (mem_range.mp ha).le
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

theorem geo_gap {h : ℕ} {w : ℂ} {g : ℝ} (hg : ∀ a ≤ h, ‖w‖^a ≤ g) :
    ‖ev (geo h) w‖*‖1-w‖ ≤ 2*g := by
  rw [ev_geo,← norm_mul]
  have h1 : (∑ a ∈ range h, w^a)*(1-w) = 1-w^h := geom_sum_mul_neg w h
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,norm_pow]
  have h2 := hg 0 (Nat.zero_le _)
  have h3 := hg h le_rfl
  rw [pow_zero] at h2
  linarith

theorem weighted_binomial (n : ℕ) (a b : ℝ) :
    (∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*(a^i*b^(n-i))))*(a+b) =
      (a+b)^n*((a+b)+n*a) := by
  have h0 (n : ℕ) : ∑ i ∈ range (n+1), (n.choose i:ℝ)*(a^i*b^(n-i)) = (a+b)^n := by
    rw [add_pow]; exact sum_congr rfl fun i _ => by ring
  have h1 : (∑ i ∈ range (n+1), (i:ℝ)*(n.choose i*(a^i*b^(n-i))))*(a+b) = (a+b)^n*(n*a) := by
    rcases n with _ | n
    · simp
    · rw [sum_range_succ']
      have h2 (i : ℕ) : ((i+1:ℕ):ℝ)*((n+1).choose (i+1)*(a^(i+1)*b^(n+1-(i+1)))) =
          ((n+1:ℕ):ℝ)*a*(n.choose i*(a^i*b^(n-i))) := by
        have h3 : ((n+1:ℕ):ℝ)*n.choose i = (n+1).choose (i+1)*((i+1:ℕ):ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n i
        rw [Nat.add_sub_add_right,pow_succ]
        linear_combination (-(a^i*a*b^(n-i)))*h3
      simp only [h2,← mul_sum,h0]
      push_cast; ring
  simp only [add_mul (_:ℝ) 1,one_mul,sum_add_distrib]
  rw [add_mul,h1,h0]; ring

theorem parallelogram (w : ℂ) : ‖1-w‖^2+‖1+w‖^2 = 2*(1+‖w‖^2) := by
  have h : (((‖1-w‖^2+‖1+w‖^2:ℝ)):ℂ) = ((2*(1+‖w‖^2):ℝ):ℂ) := by
    push_cast
    have h1 := norm_conj (1-w)
    have h2 := norm_conj (1+w)
    have h3 := norm_conj w
    push_cast at h1 h2 h3
    rw [h1,h2,h3]
    simp only [map_sub,map_add,map_one]; ring
  exact_mod_cast h

/-- The weighted size of all patterns at one point. -/
theorem pattern_size {h n : ℕ} {w : ℂ} {g : ℝ} (hg : ∀ a ≤ h, ‖w‖^a ≤ g) :
    ∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*‖ev (shape h n i) w‖) ≤
      (2*(1+‖w‖^2))^n*(g^2*(h^2+2*n))*‖ev (geo h) w‖^2 := by
  set G := ‖ev (geo h) w‖ with hG
  set a := ‖1-w‖^2 with ha
  set b := ‖1+w‖^2 with hb
  have hab : a+b = 2*(1+‖w‖^2) := parallelogram w
  have hs : 2 ≤ a+b := by rw [hab]; nlinarith [sq_nonneg ‖w‖]
  have h1 (i : ℕ) : ((i:ℝ)+1)*(n.choose i*‖ev (shape h n i) w‖) =
      G^4*(((i:ℝ)+1)*(n.choose i*(a^i*b^(n-i)))) := by
    rw [ev_shape,norm_mul,norm_mul,norm_pow,norm_pow,norm_pow,pow_mul,pow_mul]; ring
  simp only [h1]
  rw [← mul_sum,← hab]
  have h2 := weighted_binomial n a b
  have h3 : ∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*(a^i*b^(n-i))) ≤ (a+b)^n*(1+n*a/2) := by
    have h4 : 0 < a+b := by linarith
    rw [← mul_le_mul_iff_left₀ h4,h2,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : 0 ≤ (n:ℝ)*a/2 := by positivity
    nlinarith
  have hg0 : 0 ≤ g := zero_le_one.trans (by simpa using hg 0 (Nat.zero_le _))
  have h5 : G^2 ≤ (h*g)^2 := pow_le_pow_left₀ (norm_nonneg _) (geo_size hg) 2
  have h6 : G^2*a ≤ (2*g)^2 := by
    rw [ha,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (geo_gap hg) 2
  calc _ ≤ G^4*((a+b)^n*(1+n*a/2)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (a+b)^n*(G^2+n/2*(G^2*a))*G^2 := by ring
    _ ≤ (a+b)^n*((h*g)^2+n/2*(2*g)^2)*G^2 := by gcongr
    _ = _ := by ring

/-- One coefficient of all patterns, bounded on a circle of radius ρ. -/
theorem pattern_coeff {h n : ℕ} (hh : 0 < h) {ρ g : ℝ} (hρ : 0 < ρ) (hg : ∀ a ≤ h, ρ^a ≤ g) (k : ℕ)
    (hk : k ≤ 2*(2*(h-1)+n)) :
    (∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*|(shape h n i).coeff k|))*ρ^k ≤
      (2*(1+ρ^2))^n*(g^4*(h*(h^2+2*n))) := by
  set M := 2*(2*(h-1)+n)+h+1 with hM
  have hM0 : 0 < M := by omega
  have hM1 : (0:ℝ) < M := Nat.cast_pos.mpr hM0
  have hg1 : 1 ≤ g := by simpa using hg 0 (Nat.zero_le _)
  have h1 (i : ℕ) (hi : i ∈ range (n+1)) : (M:ℝ)*(|(shape h n i).coeff k| *ρ^k) ≤
      ∑ t ∈ range M, ‖ev (shape h n i) (spot M ρ t)‖ := by
    have hi := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have := Degree.coeff_circle (shape h n i) (M:=M) ((shape_degree hi).trans_lt (by omega)) k
      (by omega) ρ
    rwa [abs_of_pos hρ] at this
  have h2 : (M:ℝ)*((∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*|(shape h n i).coeff k|))*ρ^k) ≤
      ∑ t ∈ range M, ∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*‖ev (shape h n i) (spot M ρ t)‖) := by
    rw [sum_comm,sum_mul,mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum,← mul_sum]
    calc _ = ((i:ℝ)+1)*(n.choose i*((M:ℝ)*(|(shape h n i).coeff k| *ρ^k))) := by ring
      _ ≤ _ := by have := h1 i hi; gcongr
  have h3 : ∑ t ∈ range M, ∑ i ∈ range (n+1),
      ((i:ℝ)+1)*(n.choose i*‖ev (shape h n i) (spot M ρ t)‖) ≤
      (2*(1+ρ^2))^n*(g^2*(h^2+2*n))*(M*(h*g^2)) := by
    calc _ ≤ ∑ t ∈ range M, (2*(1+ρ^2))^n*(g^2*(h^2+2*n))*‖ev (geo h) (spot M ρ t)‖^2 :=
          sum_le_sum fun t _ => by
            have e := spot_norm hM0 hρ.le t
            have := pattern_size (h:=h) (n:=n) (w:=spot M ρ t) (g:=g) (by rw [e]; exact hg)
            rwa [e] at this
      _ = (2*(1+ρ^2))^n*(g^2*(h^2+2*n))*(M*∑ a ∈ range h, ρ^(2*a)) := by
          rw [← mul_sum,geo_mean (by omega)]
      _ ≤ _ := by
          have : ∑ a ∈ range h, ρ^(2*a) ≤ h*g^2 := by
            calc _ ≤ ∑ _a ∈ range h, g^2 := sum_le_sum fun a ha => by
                  rw [mul_comm,pow_mul]
                  exact pow_le_pow_left₀ (by positivity) (hg a (mem_range.mp ha).le) 2
              _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
          gcongr
  refine le_of_mul_le_mul_left ((h2.trans h3).trans_eq ?_) hM1
  ring

#print axioms JointRanks.Circle.pattern_coeff
end JointRanks.Circle
