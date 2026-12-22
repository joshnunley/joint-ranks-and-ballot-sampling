import ReserveCover
import ReserveSizes
import ShortUpper

/-! The first and the deep ranks at total mass close to 2√(2 m V(L/2)). -/
noncomputable section
namespace JointRanks.Degree
open Finset Real JointRanks.Reading JointRanks.Rare

/-- Conditions on a plan with a small number a, for all sizes. -/
structure Fine {m : ℕ} [NeZero m] (D : Plan m) (Z : D.Tune) (T d p : ℕ) (κ a A E θ W : ℝ) : Prop where
  hW : W = 2*V (D.deepL Z.ρ (2*Z.q)/2)
  hς : Z.ς = a^10
  hlam : 1000 ≤ log (m:ℝ)
  ha : 0 < a
  hκ : 16*a ≤ κ
  hκ1 : κ ≤ 1/2
  hal : 1 ≤ a*log m
  k1 : Z.C₁/2 ≤ exp (E/4)/a
  k2 : Z.C₂+Z.C₁ ≤ exp E/a
  c2 : (1+D.n/(Z.q:ℝ)^2)/2 ≤ 1/a
  hΓ : (D.b:ℝ)/D.u ≤ W/a
  hG : 7*a*(((2*Z.q:ℕ):ℝ)^2/((D.n:ℝ)+1)*(4*D.deepL Z.ρ (2*Z.q))) ≤ κ*W
  hE0 : 0 ≤ E
  hE : E ≤ (1-θ)*A
  hθ : 0 < θ
  hθ1 : θ ≤ 1/8
  hA : 10000*exp (-(θ*A)) ≤ a^50
  hp : (log (m:ℝ))^(p+60) ≤ exp (log m/100)
  hW1 : W ≤ 3*log m
  hd : D.h+D.u+D.n ≤ d
  hdL : ((D.h+D.u+D.n:ℕ):ℝ) ≤ log m
  hb : (D.b:ℝ) ≤ (log (m:ℝ))^2
  hv : ((2*Z.q:ℕ):ℝ) ≤ log m
  hA1 : exp A ≤ (log (m:ℝ))^p
  hE2 : 2*E-A ≤ log (log m)-θ*A
  hT : √((m:ℝ)*W)*exp A ≤ 5*T
  hT1 : (T:ℝ) ≤ √(m:ℝ)*(log m)^p
  hc0 : (log (m:ℝ))^10 ≤ D.cut 0

namespace Fine
variable {m T d p : ℕ} [NeZero m] {D : Plan m} {Z : D.Tune} {κ a A E θ W : ℝ}
  (s : Fine D Z T d p κ a A E θ W)

/-- Scale of the uniform payment. -/
def unit (m : ℕ) (W : ℝ) : ℝ := √(W/m)

omit [NeZero m] in
theorem unit_facts (hm : 0 < (m:ℝ)) (hW : 0 < W) : 0 < unit m W ∧ unit m W^2*m = W ∧
    √((m:ℝ)*W) = W/unit m W ∧ m*unit m W = √((m:ℝ)*W) := by
  have h0 : 0 < unit m W := by unfold unit; positivity
  have h1 : unit m W^2*m = W := by unfold unit; rw [sq_sqrt (by positivity)]; field_simp
  have h2 : √((m:ℝ)*W) = W/unit m W := by
    rw [eq_div_iff h0.ne']
    unfold unit
    rw [← sqrt_mul (by positivity),show (m:ℝ)*W*(W/m) = W^2 by field_simp,sqrt_sq hW.le]
  exact ⟨h0,h1,h2,by rw [h2,eq_div_iff h0.ne']; linarith⟩

include s

theorem width : 1/2 ≤ W ∧ 0 ≤ D.deepL Z.ρ (2*Z.q) ∧ D.deepL Z.ρ (2*Z.q) ≤ W := by
  have hL0 : 0 ≤ D.deepL Z.ρ (2*Z.q) := D.deepL_nonneg Z.hρ
  have hVL := value_lower (L:=D.deepL Z.ρ (2*Z.q)/2) (by positivity)
  have hVg := value_ge (D.deepL Z.ρ (2*Z.q)/2)
  rw [s.hW]
  exact ⟨by linarith,hL0,by linarith⟩

theorem powers : (m:ℝ) = exp (log (m:ℝ)/100)^100 ∧ exp (log (m:ℝ)/100)^50 = √(m:ℝ) ∧
    3*log (m:ℝ) ≤ m := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hl := s.hlam
  have h1 : (m:ℝ) = exp (log (m:ℝ)/100)^100 := by
    rw [← exp_nat_mul,show ((100:ℕ):ℝ)*(log (m:ℝ)/100) = log m by push_cast; ring,exp_log hm0]
  refine ⟨h1,?_,?_⟩
  · rw [show exp (log (m:ℝ)/100)^50 = √((exp (log (m:ℝ)/100)^50)^2) from
      (sqrt_sq (by positivity)).symm,← pow_mul,← h1]
  · have h2 : log (m:ℝ) ≤ exp (log (m:ℝ)/100) :=
      le_trans (le_self_pow₀ (by linarith) (by omega)) s.hp
    have h3 : 3 ≤ exp (log (m:ℝ)/100) := by linarith
    calc 3*log (m:ℝ) ≤ exp (log (m:ℝ)/100)*exp (log (m:ℝ)/100) := by gcongr
      _ = exp (log (m:ℝ)/100)^2 := by ring
      _ ≤ exp (log (m:ℝ)/100)^100 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = _ := h1.symm

theorem A_large : 0 ≤ A ∧ 10000/a^2 ≤ exp A := by
  have ha := s.ha; have hκ := s.hκ; have hκ1 := s.hκ1; have hθ := s.hθ; have hθ1 := s.hθ1
  have hA0 : 0 ≤ A := by
    have h1 := s.hE0.trans s.hE
    exact nonneg_of_mul_nonneg_right h1 (by linarith)
  have hz : 10000/a^50 ≤ exp (θ*A) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : exp (θ*A)*exp (-(θ*A)) = 1 := by rw [← exp_add]; simp
    calc 10000 = exp (θ*A)*(10000*exp (-(θ*A))) := by linear_combination -10000*h1
      _ ≤ _ := mul_le_mul_of_nonneg_left s.hA (exp_pos _).le
  have ha50 : a^50 ≤ a^2 := pow_le_pow_of_le_one ha.le (by linarith) (by norm_num)
  refine ⟨hA0,?_⟩
  calc _ ≤ 10000/a^50 := div_le_div_of_nonneg_left (by norm_num) (by positivity) ha50
    _ ≤ exp (θ*A) := hz
    _ ≤ _ := exp_le_exp.mpr (by nlinarith)

/-- The number of draws is at least a multiple of the mass. -/
theorem draws_room : 1 ≤ √((m:ℝ)*W) ∧ (T:ℝ)/5 ≤ (T/4:ℕ) ∧ 2000*(√((m:ℝ)*W)/a^2) ≤ T := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have ha := s.ha; have hκ := s.hκ; have hκ1 := s.hκ1
  obtain ⟨w1,_⟩ := s.width
  obtain ⟨_,hAe⟩ := s.A_large
  have hm3 := s.powers.2.2
  have hl := s.hlam
  have h0 : 1 ≤ √((m:ℝ)*W) := by rw [one_le_sqrt]; nlinarith
  have ha2 : a^2 ≤ 1 := pow_le_one₀ ha.le (by linarith)
  have h1 : 2000*(√((m:ℝ)*W)/a^2) ≤ T := by
    have h2 : √((m:ℝ)*W)*(10000/a^2) ≤ √((m:ℝ)*W)*exp A := by gcongr
    have h3 : √((m:ℝ)*W)*(10000/a^2) = 10000*(√((m:ℝ)*W)/a^2) := by ring
    linarith [s.hT]
  refine ⟨h0,?_,h1⟩
  have h2 : 1 ≤ √((m:ℝ)*W)/a^2 := by rw [le_div_iff₀ (by positivity)]; linarith
  have h3 : T < 4*(T/4+1) := by omega
  have h4 : (T:ℝ) < 4*(((T/4:ℕ):ℝ)+1) := by exact_mod_cast h3
  linarith

theorem small_reads (y : ℕ) (hy : y ≤ D.h+D.u+D.n) : (y:ℝ) ≤ log m := (Nat.cast_le.mpr hy).trans s.hdL

theorem big : Field.Big κ a A E θ W (unit m W) (Z.C₁/2) (Z.C₂+Z.C₁) ((1+D.n/(Z.q:ℝ)^2)/2)
    ((D.b:ℝ)/D.u) (((2*Z.q:ℕ):ℝ)^2/((D.n:ℝ)+1)*(4*D.deepL Z.ρ (2*Z.q))) (4*D.deepL Z.ρ (2*Z.q))
    ((T/4:ℕ):ℝ) D.h D.b D.u m (log m) (exp (log m/100)) p := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨w1,w2,w3⟩ := s.width
  obtain ⟨u1,u2,u3,u4⟩ := unit_facts (m:=m) (W:=W) hm0 (by linarith)
  obtain ⟨e1,e2,e3⟩ := s.powers
  obtain ⟨_,r2,_⟩ := s.draws_room
  have c1 := Z.hC₁
  have c2 := Z.hC₂
  have hW1 := s.hW1
  have ub : unit m W ≤ 1 := by
    unfold unit; rw [sqrt_le_one,div_le_one hm0]; linarith
  have hn : W*exp A ≤ 25*(((T/4:ℕ):ℝ)*unit m W) := by
    have h1 : W*exp A = √((m:ℝ)*W)*exp A*unit m W := by rw [u3]; field_simp
    rw [h1,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [s.hT]) u1.le
  have hU : (1:ℝ) ≤ D.u := by exact_mod_cast D.draw
  have hN2 : ((T/4:ℕ):ℝ) ≤ exp (log (m:ℝ)/100)^50*(log m)^p := by
    rw [e2]; exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans s.hT1
  exact
    { ha := s.ha, hκ := s.hκ, hκ1 := s.hκ1, hW := w1, hβ := u1, hβ1 := ub
      k₁0 := by positivity, k₁1 := s.k1, k₂0 := by positivity, k₂1 := s.k2, c₂1 := s.c2
      Γ0 := by positivity, Γ1 := s.hΓ, G0 := by positivity, G1 := s.hG
      L0 := by positivity, L1 := by linarith
      hE0 := s.hE0, hE := s.hE, hθ := s.hθ, hθ1 := s.hθ1, hA := s.hA, hn := hn
      hlam := s.hlam, hal := s.hal, hm := e1, hr := rfl, hp := s.hp, hWm := u2, hW1 := hW1
      U₀0 := Nat.cast_nonneg D.h, U₀1 := s.small_reads D.h (by omega)
      U₁0 := Nat.cast_nonneg D.b, U₁1 := s.hb
      U₂0 := hU, U₂1 := s.small_reads D.u (by omega)
      hn1 := hN2, hA1 := s.hA1, hE2 := s.hE2 }

theorem sizes : ∃ (Q : Z.base.Rates) (R : Q.Runs), Q.β = unit m W ∧ Q.κ = κ ∧ Q.N = T/4 ∧ R.N₀ = T/4 ∧
    Plan.Fits R ((1+5*κ)*√((m:ℝ)*W)) (κ*√((m:ℝ)*W)) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨w1,_⟩ := s.width
  have hW0 : 0 < W := by linarith
  have hκ0 : 0 < κ := by linarith [s.hκ,s.ha]
  obtain ⟨u1,u2,u3,u4⟩ := unit_facts (m:=m) (W:=W) hm0 hW0
  have hV : Z.base.V₀ = W := s.hW.symm
  have b := s.big
  have b' : Field.Big κ a A E θ Z.base.V₀ (unit m W) Z.base.k₁ Z.base.k₂ Z.base.c₂ Z.base.Γ Z.base.G₁
      Z.base.L₁ ((T/4:ℕ):ℝ) Z.base.U₀ Z.base.U₁ Z.base.U₂ (Fintype.card (Fin m)) (log m)
      (exp (log m/100)) p := by
    rw [hV,Fintype.card_fin]; exact b
  obtain ⟨Q,R,q1,q2,q3,q4,f1,f2,f3,f4,f5,f6⟩ := Field.sizes_exist Z.base b' s.hς
  have e1 : κ*Z.base.V₀/unit m W = κ*√((m:ℝ)*W) := by rw [hV,u3]; ring
  have e2 : Z.base.V₀/unit m W = √((m:ℝ)*W) := by rw [hV,u3]
  rw [e1] at f1 f4 f5
  rw [e2] at f1 f2
  exact ⟨Q,R,q1,q2,q3,q4,⟨by positivity,by positivity,f1,f2,f3,f4,f5,f6⟩⟩

/-- The cover with all sizes chosen. -/
theorem cover : Covered T m (perDraw d) ((2+40*κ)*√((m:ℝ)*W))
    (ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hu := D.draw
  have hu' : (0:ℝ) < D.u := Nat.cast_pos.mpr hu
  have ha := s.ha; have hκ := s.hκ; have hκ1 := s.hκ1; have hal := s.hal; have hlam := s.hlam
  obtain ⟨w1,_⟩ := s.width
  have hW0 : 0 < W := by linarith
  have hκ0 : 0 < κ := by linarith
  obtain ⟨u1,u2,u3,u4⟩ := unit_facts (m:=m) (W:=W) hm0 hW0
  obtain ⟨m1,_,m3⟩ := s.draws_room
  obtain ⟨Q,R,q1,q2,q3,q4,hfit⟩ := s.sizes
  have hsmall := s.small_reads D.u (by omega)
  have hv := s.hv
  have hc0 := s.hc0
  have hΓ := s.hΓ
  have hd := s.hd
  set M := √((m:ℝ)*W) with hM
  set β := unit m W with hβ
  set lam := log (m:ℝ) with hlamdef
  have hl0 : 0 < lam := by linarith
  have hM0 : 0 < M := by linarith
  have hK0 : 0 < M/(κ*a) := by positivity
  set K := ⌈M/(κ*a)⌉₊ with hK
  have hK1 : M/(κ*a) ≤ K := Nat.le_ceil _
  have hKc : (K:ℝ) < M/(κ*a)+1 := Nat.ceil_lt_add_one hK0.le
  have hKa : M/(κ*a) ≤ M/a^2/16 := by
    rw [div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hM0.le
    calc a^2*16 = 16*a*a := by ring
      _ ≤ κ*a := by gcongr
  have hMa : 1 ≤ M/a^2 := by
    have ha2 : a^2 ≤ 1 := pow_le_one₀ ha.le (by linarith)
    rw [le_div_iff₀ (by positivity)]; linarith
  have hK2 : (K:ℝ) ≤ 2*(M/a^2) := by linarith
  have hKT : 4*K ≤ T := by
    have : 4*(K:ℝ) ≤ T := by linarith
    exact_mod_cast this
  have hKp : 0 < K := Nat.ceil_pos.mpr hK0
  have hKN : K+(R.N₀+(Q.N+Q.N)) ≤ T := by rw [q3,q4]; omega
  have hcut : (0:ℝ) < D.cut 0 := lt_of_lt_of_le (by positivity) hc0
  have hτ : ((2*Z.q:ℕ):ℝ)^2 ≤ 3*(((2*Z.q:ℕ):ℝ)^2/(3*D.cut 0))*D.cut 0 := by
    refine le_of_eq ?_
    field_simp
  have hcov := Plan.reserve_cover (T:=T) (limit:=perDraw d) (K:=K) (τ:=((2*Z.q:ℕ):ℝ)^2/(3*D.cut 0))
    hfit hKp hKN (by positivity) hτ perDraw_none
    ⟨0,by omega⟩ (perDraw_one (by omega) _) (fun ξ j => by
      dsimp only
      split
      · exact (D.asked_card _).trans hd
      · simp)
  refine hcov.mono ?_ subset_rfl
  rw [q1,q2]
  clear_value K
  have hκl : 16 ≤ κ*lam := by nlinarith
  have hai : 1/a^2 ≤ lam^2 := by
    rw [div_le_iff₀ (by positivity),← mul_pow,mul_comm]; exact one_le_pow₀ hal
  have t1 : ((2*Z.q:ℕ):ℝ)^2/(3*D.cut 0)*K*D.u ≤ κ*M := by
    calc _ ≤ lam^2/(3*lam^10)*(2*(M/a^2))*lam := by gcongr
      _ = 2/3*M*(1/a^2)/lam^7 := by field_simp
      _ ≤ 2/3*M*lam^2/lam^7 := by gcongr
      _ = M*(2/3/lam^5) := by field_simp
      _ ≤ M*κ := by
        refine mul_le_mul_of_nonneg_left ?_ hM0.le
        rw [div_le_iff₀ (by positivity)]
        have h1 : 1 ≤ lam^4 := one_le_pow₀ (by linarith)
        calc 2/3 ≤ (16:ℝ)*1 := by norm_num
          _ ≤ κ*lam*lam^4 := by gcongr
          _ = _ := by ring
      _ = _ := by ring
  have t2 : m*((1+10*κ)*β+D.b/(D.u*K)) ≤ (1+11*κ)*M := by
    have h1 : (D.b:ℝ)/(D.u*K) ≤ κ*β := by
      calc (D.b:ℝ)/(D.u*K) = D.b/D.u/K := by rw [div_div]
        _ ≤ W/a/(M/(κ*a)) := by gcongr
        _ = κ*(W/M) := by field_simp
        _ = κ*β := by rw [u3]; field_simp
    calc _ ≤ m*((1+10*κ)*β+κ*β) := by gcongr
      _ = (1+11*κ)*(m*β) := by ring
      _ = _ := by rw [u4]
  rw [div_le_iff₀ (by linarith)]
  have h1 : 0 ≤ κ*M*(21-40*κ) := mul_nonneg (by positivity) (by linarith)
  linarith

end Fine

#print axioms JointRanks.Degree.Fine.cover
end JointRanks.Degree
