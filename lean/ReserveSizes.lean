import ReserveRule

/-! Sizes for the rule with a reserve. All sizes are powers of one small number a, up to the
scale β of the uniform payment. -/
noncomputable section
namespace JointRanks.Field
open Finset Real

/-- Bounds for the estimates in terms of the small number a and the exponents A and E. -/
structure Small (κ a A E θ W β k₁ k₂ c₂ Γ G₁ L₁ n : ℝ) : Prop where
  ha : 0 < a
  hκ : 16*a ≤ κ
  hκ1 : κ ≤ 1/2
  hW : 1/2 ≤ W
  hβ : 0 < β
  hβ1 : β ≤ 1
  k₁0 : 0 ≤ k₁
  k₁1 : k₁ ≤ exp (E/4)/a
  k₂0 : 0 ≤ k₂
  k₂1 : k₂ ≤ exp E/a
  c₂1 : c₂ ≤ 1/a
  Γ0 : 0 ≤ Γ
  Γ1 : Γ ≤ W/a
  G0 : 0 ≤ G₁
  G1 : 7*a*G₁ ≤ κ*W
  L0 : 0 ≤ L₁
  L1 : L₁ ≤ 4*W
  hE0 : 0 ≤ E
  hE : E ≤ (1-θ)*A
  hθ : 0 < θ
  hθ1 : θ ≤ 1/8
  hA : 10000*exp (-(θ*A)) ≤ a^50
  hn : W*exp A ≤ 25*(n*β)

namespace Small
variable {κ a A E θ W β k₁ k₂ c₂ Γ G₁ L₁ n : ℝ} (s : Small κ a A E θ W β k₁ k₂ c₂ Γ G₁ L₁ n)
include s

theorem a_small : a ≤ 1/32 := by linarith [s.hκ,s.hκ1]

theorem pow_small {i j : ℕ} (h : i ≤ j) : a^j ≤ a^i :=
  pow_le_pow_of_le_one s.ha.le (by linarith [s.a_small]) h

theorem A_nonneg : 0 ≤ A := by
  have h1 := s.hE0; have h2 := s.hE; have h3 := s.hθ1; have h4 := s.hθ
  by_contra h
  have : (1-θ)*A < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.mp h)
  linarith

theorem n_pos : 0 < n := by
  have h1 := s.hW; have h2 := s.hβ; have h3 := s.hn
  have h4 : 0 < W*exp A := mul_pos (by linarith) (exp_pos _)
  exact pos_of_mul_pos_left (by linarith : 0 < n*β) h2.le

/-- Four products of exponentials. -/
theorem decay : exp (E/4)^2*exp (-A) ≤ exp (-(θ*A)) ∧ exp E*exp (-A) ≤ exp (-(θ*A)) ∧
    exp (-(3*A/4)) ≤ exp (-(θ*A)) ∧ exp (-(3*A/4))*exp (E/4)^2 ≤ exp (-(θ*A)) ∧
    exp (θ*A) ≤ exp (-(3*A/4))*exp A ∧ exp (-A) ≤ exp (-(θ*A)) := by
  have hA := s.A_nonneg; have hE := s.hE; have hθ := s.hθ; have hθ1 := s.hθ1
  have h1 : θ*A ≤ 1/8*A := mul_le_mul_of_nonneg_right hθ1 hA
  have h0 : 0 ≤ θ*A := mul_nonneg hθ.le hA
  rw [← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add]
  push_cast
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply exp_le_exp.mpr <;> linarith

theorem inverse_draws : 1/n ≤ 25*β/W*exp (-A) := by
  have hn := s.n_pos; have h1 := s.hn
  have hW : 0 < W := by linarith [s.hW]
  rw [exp_neg,div_mul_eq_mul_div,div_le_div_iff₀ hn hW,← div_eq_mul_inv,div_mul_eq_mul_div,
    le_div_iff₀ (exp_pos _)]
  linarith

/-- Noise of the estimates of the smaller charge. -/
theorem noise_one : k₁^2*Γ/n ≤ a^47*β/400 := by
  have ha := s.ha; have hβ := s.hβ
  have hW : 0 < W := by linarith [s.hW]
  obtain ⟨d1,_⟩ := s.decay
  have h1 : k₁^2 ≤ exp (E/4)^2/a^2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ s.k₁0 s.k₁1 2
  have h2 := s.inverse_draws
  have hn := s.n_pos
  calc k₁^2*Γ/n = k₁^2*Γ*(1/n) := by ring
    _ ≤ exp (E/4)^2/a^2*(W/a)*(25*β/W*exp (-A)) := by
      have := s.Γ0; have := s.Γ1
      gcongr
    _ = 25*β/a^3*(exp (E/4)^2*exp (-A)) := by field_simp
    _ ≤ 25*β/a^3*(a^50/10000) := by
      gcongr; linarith [s.hA]
    _ = _ := by field_simp; norm_num

theorem noise_two : k₂*Γ/n ≤ a^48*β/400 := by
  have ha := s.ha; have hβ := s.hβ
  have hW : 0 < W := by linarith [s.hW]
  obtain ⟨_,d1,_⟩ := s.decay
  have h2 := s.inverse_draws
  have hn := s.n_pos
  calc k₂*Γ/n = k₂*Γ*(1/n) := by ring
    _ ≤ exp E/a*(W/a)*(25*β/W*exp (-A)) := by
      have := s.Γ0; have := s.Γ1; have := s.k₂1
      gcongr
    _ = 25*β/a^2*(exp E*exp (-A)) := by field_simp
    _ ≤ 25*β/a^2*(a^50/10000) := by
      gcongr; linarith [s.hA]
    _ = _ := by field_simp; norm_num

theorem noise_three {lam : ℝ} (hl : 0 < lam) (h : 2*E-A ≤ log lam-θ*A) : k₂^2*Γ/n ≤ lam*a^47*β/400 := by
  have ha := s.ha; have hβ := s.hβ
  have hW : 0 < W := by linarith [s.hW]
  have d1 : exp E^2*exp (-A) ≤ lam*exp (-(θ*A)) := by
    rw [← exp_nat_mul,← exp_add]
    nth_rewrite 1 [← exp_log hl]
    rw [← exp_add]
    apply exp_le_exp.mpr; push_cast; linarith
  have h1 : k₂^2 ≤ exp E^2/a^2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ s.k₂0 s.k₂1 2
  have h2 := s.inverse_draws
  have hn := s.n_pos
  calc k₂^2*Γ/n = k₂^2*Γ*(1/n) := by ring
    _ ≤ exp E^2/a^2*(W/a)*(25*β/W*exp (-A)) := by
      have := s.Γ0; have := s.Γ1
      gcongr
    _ = 25*β/a^3*(exp E^2*exp (-A)) := by field_simp
    _ ≤ 25*β/a^3*(lam*exp (-(θ*A))) := by gcongr
    _ ≤ 25*β/a^3*(lam*(a^50/10000)) := by
      gcongr; linarith [s.hA]
    _ = _ := by field_simp; norm_num

theorem draws_large : 1/n ≤ a^50*β/200 := by
  have ha := s.ha; have hβ := s.hβ
  have hW := s.hW
  have h2 := s.inverse_draws
  have d := s.decay.2.2.2.2.2
  refine h2.trans ?_
  have h3 : 25*β/W ≤ 50*β := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  calc _ ≤ 50*β*(a^50/10000) := by gcongr; linarith [s.hA]
    _ = _ := by ring

theorem size_noise : k₁^2*Γ/n*c₂ ≤ a^2*(a^4*β) ∧ k₁^2*Γ/n*(β/a) ≤ (κ*(a^4*β)/4)^2 ∧
    k₁^2*Γ/n*(β/a) ≤ (κ*β*a^6/5)^2 ∧ k₁^2*Γ/n*(4*a^6*β/(a^4*β)^2+7/(a^4*β)) ≤ a := by
  have ha := s.ha; have hβ := s.hβ; have hκ := s.hκ; have ha1 := s.a_small
  have hκ0 : 0 < κ := by linarith
  have hn := s.n_pos
  have h1 := s.noise_one
  have h0 : 0 ≤ k₁^2*Γ/n := by have := s.Γ0; positivity
  have h2 : k₁^2*Γ/n*(β/a) ≤ a^46*β^2/400 := by
    calc _ ≤ a^47*β/400*(β/a) := by gcongr
      _ = _ := by field_simp
  have h3 : (κ*β*a^6/5)^2 ≥ a^14*β^2 := by
    have : 16*a*β*a^6/5 ≤ κ*β*a^6/5 := by gcongr
    calc a^14*β^2 ≤ (16*a*β*a^6/5)^2 := by
          have : 0 ≤ a^14*β^2 := by positivity
          linarith [show (16*a*β*a^6/5)^2 = 256/25*(a^14*β^2) by ring]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) this 2
  have h4 : a^46*β^2/400 ≤ a^14*β^2 := by
    have : a^46*β^2 ≤ a^14*β^2 := by gcongr ?_*_; exact s.pow_small (by norm_num)
    have : 0 ≤ a^46*β^2 := by positivity
    linarith
  refine ⟨?_,?_,h2.trans (h4.trans h3),?_⟩
  · calc _ ≤ a^47*β/400*(1/a) := mul_le_mul_of_nonneg_left s.c₂1 h0 |>.trans (by gcongr)
      _ = a^46*β/400 := by field_simp
      _ ≤ a^46*β := by have : 0 ≤ a^46*β := by positivity
                       linarith
      _ ≤ a^6*β := by gcongr ?_*_; exact s.pow_small (by norm_num)
      _ = _ := by ring
  · refine h2.trans (h4.trans (h3.le.trans (pow_le_pow_left₀ (by positivity) ?_ 2)))
    have : a^6 ≤ a^4 := s.pow_small (by norm_num)
    have h5 : κ*β*a^6 ≤ κ*β*a^4 := by gcongr
    have h6 : 0 ≤ κ*β*a^4 := by positivity
    linarith
  · have e : 4*a^6*β/(a^4*β)^2+7/(a^4*β) = (4*a^2+7)/(a^4*β) := by field_simp
    rw [e]
    calc _ ≤ a^47*β/400*((4*a^2+7)/(a^4*β)) := by gcongr
      _ = a^43*((4*a^2+7)/400) := by field_simp
      _ ≤ a^43*1 := by
        gcongr
        have : a^2 ≤ a^0 := s.pow_small (by norm_num)
        rw [pow_zero] at this; linarith
      _ ≤ _ := by have := s.pow_small (i:=1) (j:=43) (by norm_num); rw [pow_one] at this; linarith

theorem size_long : (1+2*k₂*Γ/(a^4*β))*4 ≤ n := by
  have ha := s.ha; have hβ := s.hβ
  have hn := s.n_pos
  have h1 := s.noise_two
  have h2 := s.draws_large
  have p1 : a^44 ≤ a^0 := s.pow_small (by norm_num)
  have p2 : a^50*β ≤ 1 := by
    have : a^50 ≤ a^0 := s.pow_small (by norm_num)
    rw [pow_zero] at this
    exact mul_le_one₀ this hβ.le s.hβ1
  rw [pow_zero] at p1
  have h3 : (1+2*k₂*Γ/(a^4*β))*4/n ≤ 1 := by
    calc _ = 4*(1/n)+8/(a^4*β)*(k₂*Γ/n) := by field_simp; ring
      _ ≤ 4*(a^50*β/200)+8/(a^4*β)*(a^48*β/400) := by gcongr
      _ = a^50*β/50+a^44/50 := by field_simp; ring
      _ ≤ 1 := by linarith
  rwa [div_le_one hn] at h3

end Small

/-- Sizes when the number m of names is large. -/
structure Big (κ a A E θ W β k₁ k₂ c₂ Γ G₁ L₁ n : ℝ) (U₀ U₁ U₂ m lam r : ℝ) (p : ℕ) : Prop extends
    Small κ a A E θ W β k₁ k₂ c₂ Γ G₁ L₁ n where
  hlam : 1000 ≤ lam
  hal : 1 ≤ a*lam
  hm : m = r^100
  hr : r = exp (lam/100)
  hp : lam^(p+60) ≤ r
  hWm : β^2*m = W
  hW1 : W ≤ 3*lam
  U₀0 : 0 ≤ U₀
  U₀1 : U₀ ≤ lam
  U₁0 : 0 ≤ U₁
  U₁1 : U₁ ≤ lam^2
  U₂0 : 1 ≤ U₂
  U₂1 : U₂ ≤ lam
  hn1 : n ≤ r^50*lam^p
  hA1 : exp A ≤ lam^p
  hE2 : 2*E-A ≤ log lam-θ*A

namespace Big
variable {κ a A E θ W β k₁ k₂ c₂ Γ G₁ L₁ n U₀ U₁ U₂ m lam r : ℝ} {p : ℕ}
  (s : Big κ a A E θ W β k₁ k₂ c₂ Γ G₁ L₁ n U₀ U₁ U₂ m lam r p)
include s

theorem r_large {j : ℕ} (hj : j ≤ p+60) : lam^j ≤ r :=
  (pow_le_pow_right₀ (by linarith [s.hlam]) hj).trans s.hp

theorem r_one : lam ≤ r := by simpa using s.r_large (j:=1) (by omega)

theorem a_inv (j : ℕ) : 1/a^j ≤ lam^j := by
  have ha := s.ha
  rw [div_le_iff₀ (by positivity),← mul_pow,mul_comm]
  exact one_le_pow₀ s.hal

theorem size_loss : 13/n+β/a^2*(1+exp (4+6*(1+4*(k₂^2*Γ*(β/a))/(a^4*β)^2)/n))/(4*(r^10*β)) ≤ κ/6 := by
  have ha := s.ha; have hβ := s.hβ; have hκ := s.hκ; have hn := s.n_pos; have hl := s.hlam
  have hl0 : 0 < lam := by linarith
  have hr1 := s.r_one
  have hr0 : 0 < r := by linarith
  have h1 := s.noise_three hl0 s.hE2
  have h2 := s.draws_large
  have ha1 := s.a_small
  have p1 : a^38 ≤ a^1 := s.pow_small (by norm_num)
  have p2 : a^50*β ≤ a^1*1 := mul_le_mul (s.pow_small (by norm_num)) s.hβ1 hβ.le (by positivity)
  rw [pow_one] at p1 p2
  have h3 : 6*(1+4*(k₂^2*Γ*(β/a))/(a^4*β)^2)/n ≤ 1+lam/100 := by
    calc _ = 6*(1/n)+24/(a^9*β)*(k₂^2*Γ/n) := by field_simp; ring
      _ ≤ 6*(a^50*β/200)+24/(a^9*β)*(lam*a^47*β/400) := by gcongr
      _ = 6*(a^50*β/200)+24/400*(lam*a^38) := by field_simp
      _ ≤ 1+lam/100 := by
        have : lam*a^38 ≤ lam*(1/32) := by gcongr; linarith
        linarith
  have h4 : exp (4+6*(1+4*(k₂^2*Γ*(β/a))/(a^4*β)^2)/n) ≤ 243*r := by
    calc _ ≤ exp (5+lam/100) := exp_le_exp.mpr (by linarith)
      _ = exp 1^5*r := by rw [exp_add,s.hr,← exp_nat_mul]; norm_num
      _ ≤ 3^5*r := by
        have := exp_one_lt_three.le
        gcongr
      _ = _ := by norm_num
  have h5 : β/a^2*(1+exp (4+6*(1+4*(k₂^2*Γ*(β/a))/(a^4*β)^2)/n))/(4*(r^10*β)) ≤ κ/12 := by
    calc _ ≤ β/a^2*(244*r)/(4*(r^10*β)) := by gcongr; linarith
      _ = 61*(1/a^2)/r^9 := by field_simp; norm_num
      _ ≤ 61*lam^2/r^9 := by gcongr; exact s.a_inv 2
      _ ≤ 16*a/12 := by
        rw [div_le_iff₀ (by positivity)]
        have h6 : lam^4 ≤ r := s.r_large (by omega)
        have h7 : r ≤ r^9 := le_self_pow₀ (by linarith) (by norm_num)
        have h8 : 1000*lam^3 ≤ lam^4 := by
          calc _ ≤ lam*lam^3 := by gcongr
            _ = _ := by ring
        have h9 : lam^2 ≤ a*lam^3 := by
          calc lam^2 = 1*lam^2 := by ring
            _ ≤ a*lam*lam^2 := mul_le_mul_of_nonneg_right s.hal (by positivity)
            _ = _ := by ring
        have h10 : a*(1000*lam^3) ≤ a*r^9 := mul_le_mul_of_nonneg_left (by linarith) ha.le
        have h11 : 0 ≤ a*r^9 := by positivity
        linarith
      _ ≤ _ := by linarith
  have h6 : 13/n ≤ κ/12 := by
    calc 13/n = 13*(1/n) := by ring
      _ ≤ 13*(a^50*β/200) := by gcongr
      _ ≤ _ := by linarith
  linarith

/-- The scale W/β of the total. -/
theorem scale_large : r^50/2 ≤ W/β ∧ r^48 ≤ n := by
  have hβ := s.hβ; have hW := s.hW; have hl := s.hlam; have hr1 := s.r_one
  have hr0 : 0 < r := by linarith
  have h1 : r^50/2 ≤ W/β := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp ?_
    have e : (W/β)^2 = m*W := by
      have := s.hWm
      rw [div_pow,div_eq_iff (by positivity)]
      calc W^2 = W*(β^2*m) := by rw [this]; ring
        _ = _ := by ring
    rw [e,s.hm]
    calc (r^50/2)^2 = r^100*(1/4) := by ring
      _ ≤ r^100*W := by gcongr; linarith
  refine ⟨h1,?_⟩
  have h2 := s.hn
  have h3 : 1 ≤ exp A := one_le_exp s.A_nonneg
  have h4 : W/β ≤ 25*n := by
    rw [div_le_iff₀ hβ]
    nlinarith
  have h5 : 50*r^48 ≤ r^50 := by
    calc 50*r^48 ≤ r^2*r^48 := by gcongr; nlinarith
      _ = _ := by ring
  linarith

/-- The first part of the cost of the updates. -/
theorem size_start : (1/a^10+1)*(2*U₀+k₁/(8*a^6)*U₁)/√n ≤ a^6*W/2 := by
  have ha := s.ha; have hl := s.hlam; have hr1 := s.r_one; have hW := s.hW
  have hl0 : 0 < lam := by linarith
  have hr0 : 0 < r := by linarith
  have hl1 : 1 ≤ lam := by linarith
  have h1 : r^24 ≤ √n := by
    rw [show r^24 = √((r^24)^2) from (sqrt_sq (by positivity)).symm]
    exact sqrt_le_sqrt (by rw [← pow_mul]; exact s.scale_large.2)
  have h2 : 1/a^10+1 ≤ 2*lam^10 := by
    have := s.a_inv 10; have := one_le_pow₀ (n:=10) hl1; linarith
  have h3 : k₁ ≤ lam^p*lam := by
    refine s.k₁1.trans ?_
    have h4 : exp (E/4) ≤ lam^p := by
      refine le_trans (exp_le_exp.mpr ?_) s.hA1
      have := s.hE; have := s.A_nonneg; have := s.hθ; have := s.hE0
      nlinarith
    calc _ = exp (E/4)*(1/a^1) := by rw [pow_one]; ring
      _ ≤ lam^p*lam^1 := by gcongr; exact s.a_inv 1
      _ = _ := by rw [pow_one]
  have h5 : 2*U₀+k₁/(8*a^6)*U₁ ≤ 3*lam^(p+9) := by
    have e1 : k₁/(8*a^6)*U₁ = k₁*(1/a^6)*U₁/8 := by field_simp
    have e2 : k₁*(1/a^6)*U₁ ≤ lam^p*lam*lam^6*lam^2 := by
      have := s.k₁0; have := s.U₁0; have := s.U₁1; have := s.a_inv 6
      gcongr
    have e3 : lam^p*lam*lam^6*lam^2 = lam^(p+9) := by ring
    have e4 : lam ≤ lam^(p+9) := le_self_pow₀ hl1 (by omega)
    have := s.U₀1
    have : 0 ≤ lam^(p+9) := by positivity
    linarith
  have h6 : 0 ≤ 2*U₀+k₁/(8*a^6)*U₁ := by
    have := s.k₁0; have := s.U₁0; have := s.U₀0; positivity
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) h1)]
  have h7 : 1 ≤ a^6*lam^6 := by rw [← mul_pow]; exact one_le_pow₀ s.hal
  calc _ ≤ 2*lam^10*(3*lam^(p+9)) := by gcongr
    _ = 6*lam^(p+19) := by ring
    _ ≤ a^6*lam^6*(6*lam^(p+19)) := le_mul_of_one_le_left (by positivity) h7
    _ = a^6*(6*lam^(p+25)) := by ring
    _ ≤ a^6*(1/4*lam^(p+26)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc 6*lam^(p+25) ≤ 1/4*lam*lam^(p+25) := by gcongr; linarith
        _ = _ := by ring
    _ ≤ a^6*(W/2*r) := mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) (s.r_large (by omega))
      (by positivity) (by linarith)) (by positivity)
    _ ≤ a^6*(W/2*√n) := by
      gcongr; exact (le_self_pow₀ (by linarith) (by norm_num)).trans h1
    _ = _ := by ring

/-- Change of the total payment by one draw. -/
def leap (a β n U₁ U₂ r : ℝ) : ℝ := 2*a*U₁/(β*n)+2*(2+r^10*β/(2*β))*U₂

omit s in
theorem leap_low (hβ : 0 < β) (ha : 0 < a) (hn : 0 < n) (hU : 0 ≤ U₁) (hU2 : 1 ≤ U₂) (hr : 0 < r) :
    4 ≤ leap a β n U₁ U₂ r := by
  unfold leap
  have h1 : 0 ≤ 2*a*U₁/(β*n) := by positivity
  have h2 : 2 ≤ 2+r^10*β/(2*β) := le_add_of_nonneg_right (by positivity)
  nlinarith

theorem leap_high : leap a β n U₁ U₂ r ≤ 3*r^10*lam^2 := by
  have ha := s.ha; have hβ := s.hβ; have hn := s.n_pos; have hl := s.hlam; have hr1 := s.r_one
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < lam := by linarith
  have h1 : 1/(β*n) ≤ 50 := by
    have h2 := s.hn; have h3 := one_le_exp s.A_nonneg; have hW := s.hW
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2 : 2*a*U₁/(β*n) ≤ 4*lam^2 := by
    have := s.U₁0; have := s.U₁1; have := s.a_small
    calc _ = 2*a*U₁*(1/(β*n)) := by ring
      _ ≤ 2*(1/32)*lam^2*50 := by gcongr
      _ ≤ _ := by have : 0 ≤ lam^2 := by positivity
                  linarith
  have h3 : 2*(2+r^10*β/(2*β))*U₂ ≤ (4+r^10)*lam := by
    have e : 2*(2+r^10*β/(2*β)) = 4+r^10 := by field_simp; ring
    rw [e]
    have := s.U₂1
    gcongr
  have h4 : r ≤ r^10 := le_self_pow₀ (by linarith) (by norm_num)
  have h5 : lam ≤ lam^2 := by nlinarith
  have h6 : (4:ℝ) ≤ r^10 := by linarith
  unfold leap
  calc _ ≤ 4*lam^2+(4+r^10)*lam := add_le_add h2 h3
    _ ≤ r^10*lam^2+(r^10+r^10)*lam^2 := by gcongr
    _ = _ := by ring

theorem size_tail : (a*Γ/β+(1/a^10+1)+(2+r^10*β/(2*β)))*
    exp (-((κ*W/β)^2/(8*n*leap a β n U₁ U₂ r^2))) ≤ κ*β := by
  have ha := s.ha; have hβ := s.hβ; have hn := s.n_pos; have hl := s.hlam; have hr1 := s.r_one
  have hκ := s.hκ; have hW := s.hW
  have hr0 : 0 < r := by linarith
  have hl0 : 0 < lam := by linarith
  have hl1 : 1 ≤ lam := by linarith
  have hκ0 : 0 < κ := by linarith
  have h1 := leap_low hβ ha hn s.U₁0 s.U₂0 hr0
  have h2 := s.leap_high
  set J := leap a β n U₁ U₂ r
  have h3 : 16 ≤ κ*lam := by nlinarith [s.hal]
  have h4 : 2*lam ≤ (κ*W/β)^2/(8*n*J^2) := by
    rw [le_div_iff₀ (by positivity)]
    calc 2*lam*(8*n*J^2) ≤ 2*lam*(8*(r^50*lam^p)*(3*r^10*lam^2)^2) := by
          have := s.hn1
          gcongr
      _ = 144*(r^70*lam^(p+5)) := by ring
      _ ≤ 144*(r^70*r) := by gcongr; exact s.r_large (by omega)
      _ ≤ 16^2/lam^2*(r^50/2)^2 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
        have h5 : lam^3 ≤ r := s.r_large (by omega)
        have h6 : 144*lam^2 ≤ 64*r := by
          have : lam^2*1000 ≤ lam^3 := by
            calc _ ≤ lam^2*lam := by gcongr
              _ = _ := by ring
          have : 0 ≤ lam^2 := by positivity
          linarith
        calc 144*(r^70*r)*lam^2 = r^71*(144*lam^2) := by ring
          _ ≤ r^71*(64*r) := by gcongr
          _ = 64*r^72 := by ring
          _ ≤ 64*r^100 := by gcongr; linarith; norm_num
          _ = _ := by ring
      _ ≤ (κ*W/β)^2 := by
        rw [mul_div_assoc,mul_pow,← div_pow]
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hl0]; exact h3) 2)
          (pow_le_pow_left₀ (by positivity) s.scale_large.1 2) (by positivity) (by positivity)
  have h5 : exp (-((κ*W/β)^2/(8*n*J^2))) ≤ 1/r^200 := by
    calc _ ≤ exp (-(2*lam)) := exp_le_exp.mpr (by linarith)
      _ = _ := by
        have : r^200 = exp (2*lam) := by rw [s.hr,← exp_nat_mul]; congr 1; push_cast; ring
        rw [this,exp_neg,one_div]
  have h6 : a*Γ/β+(1/a^10+1)+(2+r^10*β/(2*β)) ≤ (3*lam+2*lam^10+2+r^10)/β := by
    have e1 : a*Γ ≤ 3*lam := by
      have := s.Γ1
      rw [le_div_iff₀ ha] at this
      linarith [s.hW1]
    have e2 : 1/a^10+1 ≤ 2*lam^10/β := by
      rw [le_div_iff₀ hβ]
      have := s.a_inv 10; have := one_le_pow₀ (n:=10) hl1
      have h7 : 0 ≤ 1/a^10+1 := by positivity
      calc _ ≤ (1/a^10+1)*1 := by gcongr; exact s.hβ1
        _ ≤ _ := by linarith
    have e3 : 2+r^10*β/(2*β) ≤ (2+r^10)/β := by
      rw [le_div_iff₀ hβ]
      have e : 2+r^10*β/(2*β) = 2+r^10/2 := by field_simp
      rw [e]
      have h7 : 0 ≤ r^10 := by positivity
      calc _ ≤ (2+r^10/2)*1 := by gcongr; exact s.hβ1
        _ ≤ _ := by linarith
    calc _ ≤ 3*lam/β+2*lam^10/β+(2+r^10)/β := by gcongr
      _ = _ := by ring
  have h7 : 3*lam+2*lam^10+2+r^10 ≤ 7*r^10 := by
    have e1 : lam^10 ≤ r := s.r_large (by omega)
    have e2 : r ≤ r^10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  calc _ ≤ 7*r^10/β*(1/r^200) := by
        refine mul_le_mul (h6.trans (by gcongr)) h5 (exp_pos _).le (by positivity)
    _ ≤ κ*β := by
      rw [div_mul_div_comm,div_le_iff₀ (by positivity)]
      have e1 : κ*β*(β*r^200) = κ*(β^2*m)*r^100 := by rw [s.hm]; ring
      rw [e1,s.hWm]
      have e2 : 7*r^10*1 ≤ κ*lam*W*r^99 := by
        have : r^10 ≤ r^99 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have : 7 ≤ κ*lam*W := by nlinarith
        calc _ = 7*r^10 := by ring
          _ ≤ _ := by gcongr
      calc _ ≤ κ*lam*W*r^99 := e2
        _ ≤ κ*r*W*r^99 := by gcongr
        _ = _ := by ring

theorem size_short : κ*W/β ≤ 4*n*leap a β n U₁ U₂ r := by
  have hβ := s.hβ; have hn := s.n_pos; have hr1 := s.r_one; have hl := s.hlam; have hW := s.hW
  have hr0 : 0 < r := by linarith
  have h1 := leap_low hβ s.ha hn s.U₁0 s.U₂0 hr0
  have h2 := s.hn; have h3 := s.hκ1; have ha := s.ha; have hκ := s.hκ
  have h4 : 25 ≤ exp A := by
    have h5 := s.decay.2.2.2.2.2
    have h6 := s.hA
    have h7 : a^50 ≤ a^0 := s.pow_small (by norm_num)
    rw [pow_zero] at h7
    have h8 : exp A*exp (-A) = 1 := by rw [← exp_add]; simp
    have h9 := exp_pos A
    nlinarith
  rw [div_le_iff₀ hβ]
  have h5 : W ≤ n*β := by nlinarith
  calc κ*W ≤ 1*W := by gcongr; linarith
    _ ≤ n*β := by linarith
    _ ≤ 4*n*4*β := by nlinarith [mul_pos hn hβ]
    _ ≤ _ := by gcongr

end Big

namespace Small
variable {κ a A E θ W β k₁ k₂ c₂ Γ G₁ L₁ n : ℝ} (s : Small κ a A E θ W β k₁ k₂ c₂ Γ G₁ L₁ n)
include s

theorem size_update : exp (-(3*A/4))/W*(2+k₁/(8*a^6)*Γ) ≤ 1 ∧
    2*(1/a^10+1) ≤ a^6*β*(exp (-(3*A/4))/W*n) ∧ 32 ≤ (a^6)^2*β*n ∧
    k₁^2*Γ/(32*(a^6)^2)/n ≤ (a^6)^2*β ∧
    exp (-(3*A/4))/W*(16+k₁^2*Γ/(32*(a^6)^2)*G₁+W) ≤ a^6*W/2 := by
  have ha := s.ha; have hβ := s.hβ; have hn := s.n_pos; have hW := s.hW; have ha1 := s.a_small
  have hW0 : 0 < W := by linarith
  obtain ⟨d1,d2,d3,d4,d5,d6⟩ := s.decay
  have hA := s.hA
  have hG := s.Γ0
  have hk := s.k₁0
  set z := exp (-(θ*A)) with hz
  set o := exp (-(3*A/4)) with ho
  have hz0 : 0 < z := exp_pos _
  have ho0 : 0 < o := exp_pos _
  have hzz : exp (θ*A)*z = 1 := by rw [hz,← exp_add]; simp
  have he : 1 ≤ exp (E/4) := one_le_exp (by linarith [s.hE0])
  have h0 : o*exp (E/4) ≤ z := by
    refine le_trans ?_ d4
    gcongr
    exact le_self_pow₀ he two_ne_zero
  have h1 := s.noise_one
  have p (j : ℕ) : a^j ≤ 1 := by have := s.pow_small (Nat.zero_le j); rwa [pow_zero] at this
  refine ⟨?_,?_,?_,?_,?_⟩
  · have e1 : k₁/(8*a^6)*Γ ≤ exp (E/4)*W/(8*a^8) := by
      calc _ ≤ exp (E/4)/a/(8*a^6)*(W/a) := by have := s.k₁1; have := s.Γ1; gcongr
        _ = _ := by field_simp
    calc _ ≤ o/W*(2+exp (E/4)*W/(8*a^8)) := by gcongr
      _ = 2*o/W+o*exp (E/4)/(8*a^8) := by field_simp
      _ ≤ 4*z+z/(8*a^8) := by
        gcongr
        rw [div_le_iff₀ hW0]; nlinarith
      _ ≤ 4*(a^50/10000)+a^50/10000/(8*a^8) := by gcongr <;> linarith
      _ = 4*(a^50/10000)+a^42/80000 := by field_simp; ring
      _ ≤ _ := by linarith [p 50,p 42]
  · have e1 : W/z ≤ 25*(o*(n*β)) := by
      have e2 : exp (θ*A) = 1/z := by rw [eq_div_iff hz0.ne']; exact hzz
      rw [e2] at d5
      calc W/z = W*(1/z) := by ring
        _ ≤ W*(o*exp A) := by gcongr
        _ = o*(W*exp A) := by ring
        _ ≤ o*(25*(n*β)) := mul_le_mul_of_nonneg_left s.hn ho0.le
        _ = _ := by ring
    have e2 : 1/z ≥ 10000/a^50 := by
      rw [ge_iff_le,div_le_div_iff₀ (by positivity) hz0]; linarith
    have e3 : a^6*β*(o/W*n) ≥ 400/a^44 := by
      calc a^6*β*(o/W*n) = a^6*(25*(o*(n*β)))/(25*W) := by field_simp
        _ ≥ a^6*(W/z)/(25*W) := by gcongr
        _ = a^6/25*(1/z) := by field_simp
        _ ≥ a^6/25*(10000/a^50) := by gcongr
        _ = _ := by field_simp; norm_num
    refine le_trans ?_ e3
    have e4 : 1 ≤ 1/a^10 := by rw [le_div_iff₀ (by positivity)]; linarith [p 10]
    have e5 : 1/a^10 ≤ 1/a^44 := one_div_le_one_div_of_le (by positivity) (s.pow_small (by norm_num))
    calc _ ≤ 400*(1/a^44) := by linarith
      _ = _ := by ring
  · have e1 : 1/n ≤ a^50*β/200 := s.draws_large
    rw [div_le_iff₀ hn] at e1
    have e2 : a^50*β*n ≤ (a^6)^2*β*n/32^2 := by
      have : a^50 ≤ (a^6)^2/32^2 := by
        calc a^50 = a^36*(a^2*(a^6)^2) := by ring
          _ ≤ 1*((1/32)^2*(a^6)^2) := by gcongr; exact p 36
          _ = _ := by ring
      calc _ ≤ (a^6)^2/32^2*β*n := by gcongr
        _ = _ := by ring
    linarith
  · calc _ = k₁^2*Γ/n/(32*(a^6)^2) := by ring
      _ ≤ a^47*β/400/(32*(a^6)^2) := by gcongr
      _ = a^35*β/12800 := by field_simp; norm_num
      _ ≤ a^35*β := div_le_self (by positivity) (by norm_num)
      _ ≤ a^12*β := mul_le_mul_of_nonneg_right (s.pow_small (by norm_num)) hβ.le
      _ = _ := by ring
  · have hG0 := s.G0
    have e0 : G₁ ≤ W/a := by
      rw [le_div_iff₀ ha]
      have := s.G1; have := s.hκ1; have := s.G0
      nlinarith
    have e1 : k₁^2*Γ/(32*(a^6)^2)*G₁ ≤ exp (E/4)^2*W^2/(32*a^16) := by
      have e2 : k₁^2 ≤ exp (E/4)^2/a^2 := by
        rw [← div_pow]; exact pow_le_pow_left₀ s.k₁0 s.k₁1 2
      calc _ ≤ exp (E/4)^2/a^2*(W/a)/(32*(a^6)^2)*(W/a) := by have := s.Γ1; gcongr
        _ = _ := by field_simp
    calc _ ≤ o/W*(64*W^2+exp (E/4)^2*W^2/(32*a^16)+2*W^2) := by gcongr <;> nlinarith
      _ = 66*o*W+o*exp (E/4)^2*W/(32*a^16) := by field_simp; ring
      _ ≤ 66*z*W+z*W/(32*a^16) := by gcongr
      _ ≤ 66*(a^50/10000)*W+a^50/10000*W/(32*a^16) := by gcongr <;> linarith
      _ = (66*a^44/10000+a^28/320000)*(a^6*W) := by field_simp; ring
      _ ≤ (66*1/10000+1/320000)*(a^6*W) := by gcongr; exact p 44; exact p 28
      _ ≤ _ := by have : 0 ≤ a^6*W := by positivity
                  linarith

/-- Losses in the total. -/
theorem size_waste : (κ*L₁/4+7*a*G₁)/β+
    (4*a^6/(a^4*β)+4*a^10/(a^4*β)+a^10/(2*a^6*β))*(2*L₁) ≤ 3*κ*W/β := by
  have ha := s.ha; have hβ := s.hβ; have hκ := s.hκ; have ha1 := s.a_small; have hW := s.hW
  have hκ0 : 0 < κ := by linarith
  have hL := s.L0; have hL1 := s.L1; have hG := s.G1
  have p1 : a^2 ≤ a*(1/32) := by rw [pow_two]; gcongr
  have p2 : a^6 ≤ a^2 := s.pow_small (by norm_num)
  have p3 : a^4 ≤ a^2 := s.pow_small (by norm_num)
  have e : (κ*L₁/4+7*a*G₁)/β+(4*a^6/(a^4*β)+4*a^10/(a^4*β)+a^10/(2*a^6*β))*(2*L₁) =
      (κ*L₁/4+7*a*G₁+(8*a^2+8*a^6+a^4)*L₁)/β := by field_simp; ring
  rw [e]
  gcongr
  have h1 : κ*L₁ ≤ κ*(4*W) := by gcongr
  have h2 : (8*a^2+8*a^6+a^4)*L₁ ≤ κ/16*(4*W) := by
    gcongr
    linarith
  have h3 : 0 ≤ κ*W := by have : 0 ≤ κ := by linarith
                          positivity
  linarith

theorem size_rest : a^6*W/β+4/β*(a^6*(4*L₁*β/(a^4*β)+G₁)) ≤ κ*(W/β) ∧ a^6*(1+1/a) ≤ κ ∧
    a^10*(1+β/a^2/(4*a^6*β)) ≤ κ ∧ 2*c₂*(a^4*β) ≤ κ^2*a*β ∧ c₂*β ≤ a*(β/a^2) ∧ a^4*β ≤ β/a^2 := by
  have ha := s.ha; have hβ := s.hβ; have hκ := s.hκ; have ha1 := s.a_small; have hW := s.hW
  have hκ0 : 0 < κ := by linarith
  have hL := s.L0; have hL1 := s.L1; have hG := s.G1; have hc := s.c₂1
  have p1 : a^2 ≤ a*(1/32) := by rw [pow_two]; gcongr
  have p5 : a^5 ≤ a^2 := s.pow_small (by norm_num)
  have p6 : a^6 ≤ a^2 := s.pow_small (by norm_num)
  have p10 : a^10 ≤ a^2 := s.pow_small (by norm_num)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have e : a^6*W/β+4/β*(a^6*(4*L₁*β/(a^4*β)+G₁)) = (a^6*W+16*a^2*L₁+4*a^5*(a*G₁))/β := by
      field_simp; ring
    rw [e,mul_div_assoc']
    gcongr
    have h1 : 16*a^2*L₁ ≤ 16*(a*(1/32))*(4*W) := by gcongr
    have h2 : a^6*W ≤ a*(1/32)*W := by gcongr; linarith
    have h3 : 4*a^5*(a*G₁) ≤ 4*(a*(1/32))*W := by
      have := s.G0
      gcongr
      · linarith
      · have := s.hκ1; nlinarith
    have h4 : 16*a*W ≤ κ*W := by gcongr
    linarith [mul_pos ha (by linarith : 0 < W)]
  · have e : a^6*(1+1/a) = a^6+a^5 := by field_simp
    rw [e]; linarith
  · have e : a^10*(1+β/a^2/(4*a^6*β)) = a^10+a^2/4 := by field_simp
    rw [e]; linarith
  · have h1 : 2*c₂*(a^4*β) ≤ 2*(1/a)*(a^4*β) := by gcongr
    have h2 : (16*a)^2 ≤ κ^2 := pow_le_pow_left₀ (by positivity) hκ 2
    calc _ ≤ 2*(1/a)*(a^4*β) := h1
      _ = 2*a^2*(a*β) := by field_simp
      _ ≤ κ^2*(a*β) := by gcongr; linarith [sq_nonneg a]
      _ = _ := by ring
  · calc _ ≤ 1/a*β := by gcongr
      _ = _ := by field_simp
  · rw [le_div_iff₀ (by positivity)]
    have : a^6 ≤ a^0 := s.pow_small (by norm_num)
    rw [pow_zero] at this
    calc a^4*β*a^2 = a^6*β := by ring
      _ ≤ 1*β := by gcongr
      _ = β := one_mul _

end Small

variable {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty Ω]

omit [Nonempty Ω] in
/-- The sizes meet all conditions of the rule. -/
theorem sizes_exist (F : Field Ω A) {κ a Y E θ β lam r : ℝ} {n p : ℕ}
    (s : Big κ a Y E θ F.V₀ β F.k₁ F.k₂ F.c₂ F.Γ F.G₁ F.L₁ n F.U₀ F.U₁ F.U₂ (Fintype.card A) lam r p)
    (hς : F.ς = a^10) : ∃ (Q : F.Rates) (R : Q.Runs), Q.β = β ∧ Q.κ = κ ∧ Q.N = n ∧ R.N₀ = n ∧
      F.V₀/Q.β+Q.waste+κ*F.V₀/β ≤ (1+5*κ)*(F.V₀/β) ∧
      R.ε*F.V₀/Q.β+4/Q.β*(R.ε*(4*F.L₁*Q.β/Q.h+F.G₁)) ≤ Q.κ*((1+5*κ)*(F.V₀/β)) ∧
      R.ε*(1+1/Q.χ) ≤ Q.κ ∧
      Q.most*exp (-((κ*F.V₀/β)^2/(8*Q.N*Q.jump^2))) ≤ Q.κ*Q.β ∧ κ*F.V₀/β ≤ 4*Q.N*Q.jump ∧
      F.ς*(1+Q.cap/(4*Q.δ*Q.β)) ≤ Q.κ := by
  have t := s.toSmall
  have ha := s.ha; have hβ := s.hβ; have hκ := s.hκ
  have hκ0 : 0 < κ := by linarith
  have hn : 0 < n := Nat.cast_pos.mp t.n_pos
  have hr0 : 0 < r := by linarith [s.r_one,s.hlam]
  have hW := s.hW
  have hW0 : 0 < F.V₀ := by linarith
  obtain ⟨n1,n2,n3,n4⟩ := t.size_noise
  obtain ⟨u1,u2,u3,u4,u5⟩ := t.size_update
  obtain ⟨w1,w2,w3,w4,w5,w6⟩ := t.size_rest
  have p6 : a^6 ≤ 1 := by have := t.pow_small (Nat.zero_le 6); rwa [pow_zero] at this
  let Q : F.Rates :=
    { β := β, κ := κ, χ := a, δ := a^6, ρ := 0, h := a^4*β, cap := β/a^2, t := r^10*β, N := n
      hβ := hβ, hκ := hκ0, hκ1 := s.hκ1, hχ := ha, hδ := by positivity, hδ1 := p6, hρ := le_rfl
      hh := by positivity, ht := by positivity, hN := hn
      cut := by positivity
      cut_small := by rw [mul_zero]; positivity
      cap_high := w6
      cap_charge := w5
      tiny := w4
      noise₁ := n1
      noise₂ := n2
      noise₃ := n3
      noise₄ := n4
      long := t.size_long
      loss := s.size_loss }
  let R : Q.Runs :=
    { η := exp (-(3*Y/4))/F.V₀, ε := a^6, N₀ := n
      hη := by positivity, hε := by positivity, hε1 := p6, hN₀ := hn
      step := u1
      slow := by rw [hς]; exact u2
      run₁ := u3
      run₂ := u4
      total := by
        have h1 := s.size_start
        have h2 : (Fintype.card A:ℝ)*β^2 = F.V₀ := by rw [mul_comm]; exact s.hWm
        change (1/F.ς+1)*(2*F.U₀+F.k₁/(8*a^6)*F.U₁)/√(n:ℝ)+exp (-(3*Y/4))/F.V₀*
          (16+F.k₁^2*F.Γ/(32*(a^6)^2)*F.G₁+Fintype.card A*β^2) ≤ a^6*F.V₀
        rw [hς,h2]
        linarith }
  refine ⟨Q,R,rfl,rfl,rfl,rfl,?_,?_,w2,?_,s.size_short,?_⟩
  · have h1 := t.size_waste
    have h2 : Q.waste = (κ*F.L₁/4+7*a*F.G₁)/β+
        (4*a^6/(a^4*β)+4*a^10/(a^4*β)+a^10/(2*a^6*β))*(2*F.L₁) := by
      unfold Rates.waste; rw [hς]
    rw [h2]
    change F.V₀/β+_+_ ≤ _
    have e : 3*κ*F.V₀/β+κ*F.V₀/β = 4*κ*(F.V₀/β) := by ring
    have h3 : 0 ≤ κ*(F.V₀/β) := by positivity
    linarith
  · refine w1.trans ?_
    change κ*(F.V₀/β) ≤ κ*((1+5*κ)*(F.V₀/β))
    have h3 : 0 ≤ κ*(F.V₀/β) := by positivity
    have h4 : κ*((1+5*κ)*(F.V₀/β)) = κ*(F.V₀/β)+5*κ*(κ*(F.V₀/β)) := by ring
    have h5 : 0 ≤ 5*κ*(κ*(F.V₀/β)) := by positivity
    linarith
  · have h1 := s.size_tail
    have h2 : Q.most = a*F.Γ/β+(1/a^10+1)+(2+r^10*β/(2*β)) := by
      unfold Rates.most Rates.room; rw [hς]
    rw [h2]
    exact h1
  · rw [hς]; exact w3

#print axioms JointRanks.Field.sizes_exist
end JointRanks.Field
