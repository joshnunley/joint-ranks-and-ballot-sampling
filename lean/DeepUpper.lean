import PilotCover
import BlockPlan
import ValueScale
import MatchUpper

/-! The rule with a pilot at its leading cost. All sample sizes are explicit
multiples of the mass of the lottery. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real JointRanks.Reading JointRanks.Rare Filter

/-- Choice of the step and of the numbers of draws. -/
theorem probe_price {M v l Y Z ε H₀ x b : ℝ} {K U : ℕ} (hv : 0 < v) (hl : 0 < l)
    (hl2 : l^2 = M*v) (hε : 0 < ε) (hε1 : ε ≤ 1) (hY : 0 < Y) (hZ : 0 < Z)
    (hH : H₀ ≤ Y*v^2) (hx : x ≤ Y*v) (hb : b ≤ Z*v) (hK : Z*l/ε ≤ K) (hU : 2*Y*l/ε^2 ≤ U) :
    ε/(Y*v)*x ≤ 1 ∧
      M*((v+ε/(Y*v)/2*H₀)/l+2/(U*(ε/(Y*v)))+b/K) ≤ (1+5/2*ε)*l := by
  have hM : 0 < M := by
    by_contra h
    have : M*v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hv.le
    rw [← hl2] at this
    exact absurd (pow_pos hl 2) (not_lt.mpr this)
  have hη : 0 < ε/(Y*v) := by positivity
  have hK0 : (0:ℝ) < K := lt_of_lt_of_le (by positivity) hK
  have hU0 : (0:ℝ) < U := lt_of_lt_of_le (by positivity) hU
  constructor
  · calc _ ≤ ε/(Y*v)*(Y*v) := mul_le_mul_of_nonneg_left hx hη.le
      _ = ε := by field_simp
      _ ≤ 1 := hε1
  have h1 : M*((v+ε/(Y*v)/2*H₀)/l) ≤ (1+ε/2)*l := by
    calc _ ≤ M*((v+ε/(Y*v)/2*(Y*v^2))/l) := by gcongr
      _ = (1+ε/2)*(M*v)/l := by field_simp
      _ = _ := by rw [← hl2]; field_simp
  have h2 : M*(2/(U*(ε/(Y*v)))) ≤ ε*l := by
    calc _ = 2*Y*(M*v)/(U*ε) := by field_simp
      _ = 2*Y*l^2/(U*ε) := by rw [hl2]
      _ ≤ 2*Y*l^2/((2*Y*l/ε^2)*ε) := by gcongr
      _ = _ := by field_simp
  have h3 : M*(b/K) ≤ ε*l := by
    calc _ ≤ M*(Z*v/K) := by gcongr
      _ = Z*(M*v)/K := by ring
      _ = Z*l^2/K := by rw [hl2]
      _ ≤ Z*l^2/(Z*l/ε) := by gcongr
      _ = _ := by field_simp
  calc _ = M*((v+ε/(Y*v)/2*H₀)/l)+M*(2/(U*(ε/(Y*v))))+M*(b/K) := by ring
    _ ≤ (1+ε/2)*l+ε*l+ε*l := add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-- Growth facts for large m. -/
theorem growth (ξ ε : ℝ) (hξ : 0 < ξ) (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    16 ≤ √(m:ℝ) ∧ 4 ≤ log (m:ℝ) ∧ 4/ξ ≤ log (m:ℝ) ∧ (log (m:ℝ))^10+1 < √m*log m ∧
      2*(√(m:ℝ)*log m+1) ≤ m ∧
      1+(1+2*ξ)*(log (m:ℝ)/2+log (log m)+3) ≤ (1+3*ξ)*(log m/2) ∧
      (24/ξ/ε+1)/log m ≤ ε := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp hm
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop := tendsto_log_atTop.comp hm
  have h4 : ∀ᶠ m : ℕ in atTop, (log (m:ℝ))^10+1 < √m*log m := by
    have h1 : Tendsto (fun x : ℝ => (log x)^10/x^((1:ℝ)/2)) atTop (nhds 0) := by
      have := (isLittleO_log_rpow_rpow_atTop 10 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
      refine this.congr' ?_
      filter_upwards with x
      rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,rpow_natCast]
    have h2 := (h1.comp hm).eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))
    filter_upwards [h2,hs.eventually_ge_atTop 1,hL.eventually_ge_atTop 2] with m h2 h3 h4
    simp only [Function.comp_apply,← sqrt_eq_rpow] at h2
    rw [div_lt_one (by linarith)] at h2
    nlinarith
  have h5 : ∀ᶠ m : ℕ in atTop, 2*(√(m:ℝ)*log m+1) ≤ m := by
    have h1 : Tendsto (fun x : ℝ => log x/x^((1:ℝ)/2)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
    have h2 := (h1.comp hm).eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))
    filter_upwards [h2,hs.eventually_ge_atTop 2] with m h2 h3
    simp only [Function.comp_apply,← sqrt_eq_rpow] at h2
    rw [div_lt_iff₀ (by linarith)] at h2
    have e : √(m:ℝ)*√m = m := mul_self_sqrt (Nat.cast_nonneg _)
    nlinarith
  have h6 : ∀ᶠ m : ℕ in atTop,
      1+(1+2*ξ)*(log (m:ℝ)/2+log (log m)+3) ≤ (1+3*ξ)*(log m/2) := by
    have h1 := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL).eventually
      (gt_mem_nhds (show 0 < ξ/(8*(1+2*ξ)) by positivity))
    filter_upwards [h1,hL.eventually_ge_atTop (8*(1+(1+2*ξ)*3)/ξ),hL.eventually_ge_atTop 1]
      with m h1 h2 h3
    have hl0 : (0:ℝ) < log m := by linarith
    simp only [Function.comp_apply,id] at h1
    rw [div_lt_iff₀ hl0] at h1
    rw [div_le_iff₀ hξ] at h2
    have h4 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 1+2*ξ by positivity)
    have h5 : (1+2*ξ)*(ξ/(8*(1+2*ξ))*log m) = ξ*log m/8 := by field_simp
    nlinarith
  filter_upwards [hs.eventually_ge_atTop 16,hL.eventually_ge_atTop 4,hL.eventually_ge_atTop (4/ξ),
    h4,h5,h6,hL.eventually_ge_atTop ((24/ξ/ε+1)/ε)] with m a1 a2 a3 a4 a5 a6 a7
  refine ⟨a1,a2,a3,a4,a5,a6,?_⟩
  rw [div_le_iff₀ hε] at a7
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- A plan with all the bounds that the rule needs. -/
theorem plan_large {m h u n v : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/2) (hu : 0 < u) (hv0 : 0 < v)
    (hv : v ≤ n+1) (hd : ((h+u+n:ℕ):ℝ) ≤ log m) (g1 : 16 ≤ √(m:ℝ)) (g2 : 4 ≤ log (m:ℝ))
    (g3 : 4/ξ ≤ log (m:ℝ)) (g4 : (log (m:ℝ))^10+1 < √m*log m) (g5 : 2*(√(m:ℝ)*log m+1) ≤ m)
    (g6 : 1+(1+2*ξ)*(log (m:ℝ)/2+log (log m)+3) ≤ (1+3*ξ)*(log m/2)) :
    ∃ D : Plan m, D.h = h ∧ D.u = u ∧ D.n = n ∧ D.cut 0 = ⌈(log (m:ℝ))^10⌉₊ ∧
      (∀ i < D.b, (D.cut (i+1):ℝ) ≤ (1+2*ξ)*D.cut i) ∧ ⌈√(m:ℝ)*log m⌉₊ ≤ D.cut D.b ∧
      (D.b:ℝ) ≤ 3*log m/ξ ∧ D.deepL (1+2*ξ) v ≤ (1+3*ξ)*log m/(8*(v:ℝ)^2) ∧
      log m/(8*(v:ℝ)^2) ≤ D.deepL (1+2*ξ) v := by
  set L := log (m:ℝ) with hL
  set s := √(m:ℝ) with hs
  have hs0 : 0 < s := by linarith
  have hL0 : 0 < L := by linarith
  have hss : s*s = m := mul_self_sqrt (Nat.cast_nonneg _)
  have hm0 : (0:ℝ) < m := by rw [← hss]; positivity
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr hv0
  have cast_le (a : ℕ) (ha : a ≤ h+u+n) : (a:ℝ) ≤ L := (Nat.cast_le.mpr ha).trans hd
  have hvL : (v:ℝ) ≤ L := cast_le v (by omega)
  set k := ⌈L^10⌉₊ with hk
  set J := ⌈s*L⌉₊ with hJ
  have hk1 : L^10 ≤ k := Nat.le_ceil _
  have hk2 : (k:ℝ) < L^10+1 := Nat.ceil_lt_add_one (by positivity)
  have hJ1 : s*L ≤ J := Nat.le_ceil _
  have hJ2 : (J:ℝ) < s*L+1 := Nat.ceil_lt_add_one (by positivity)
  have hL2 : L^2 ≤ L^10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hξL : 4 ≤ ξ*L := by rw [div_le_iff₀ hξ] at g3; linarith
  have hkL : L ≤ ξ*k := by
    have : ξ*L^2 ≤ ξ*k := mul_le_mul_of_nonneg_left (hL2.trans hk1) hξ.le
    nlinarith
  have hkL' : L+1 ≤ k := by nlinarith
  have hkJ : k < J := by
    have : (k:ℝ) < J := by linarith
    exact_mod_cast this
  have hJm : 2*J ≤ m := by
    have : 2*(J:ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hhk : h ≤ k := by
    have h1 : (h:ℝ) ≤ k := (cast_le h (by omega)).trans (by linarith)
    exact_mod_cast h1
  have hnk : n+1 ≤ k := by
    have h1 : (n:ℝ)+1 ≤ k := by have := cast_le n (by omega); linarith
    exact_mod_cast h1
  obtain ⟨D,rfl,rfl,rfl,hc0,hratio,hbJ,hbJ2,hbb⟩ := plan_exists (m:=m) (h:=h) (u:=u) (n:=n) (k:=k)
    (J:=J) hξ hξ1 hu hhk hnk ((cast_le u (by omega)).trans hkL) (by linarith) hkJ hJm
  have hJ0 : (0:ℝ) < J := lt_of_lt_of_le (by positivity) hJ1
  have hlogJ : log J ≤ L := log_le_log hJ0 (by
    have : 2*(J:ℝ) ≤ m := by exact_mod_cast hJm
    linarith)
  have hbL : (D.b:ℝ) ≤ 3*L/ξ := by
    refine hbb.trans ?_
    have h1 : 2*log J/ξ ≤ 2*L/ξ := by gcongr
    have h2 : 1 ≤ L/ξ := by rw [le_div_iff₀ hξ]; linarith
    calc _ ≤ L/ξ+2*L/ξ := add_le_add h2 h1
      _ = _ := by ring
  have hsum : H (D.cut D.b) ≤ L/2+log L+3 := by
    have h1 := H_le_log (D.cut D.b)
    have h2 : ((D.cut D.b:ℕ):ℝ) ≤ 4*(s*L) := by
      have h3 : ((D.cut D.b:ℕ):ℝ) ≤ 2*J := by exact_mod_cast hbJ2
      nlinarith
    have h3 : (0:ℝ) < (D.cut D.b:ℕ) := hJ0.trans_le (Nat.cast_le.mpr hbJ)
    have h4 := log_le_log h3 h2
    rw [log_mul (by norm_num) (by positivity),log_mul hs0.ne' hL0.ne',hs,log_sqrt hm0.le,← hL] at h4
    have h5 : log 4 ≤ 2 := by
      have : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
      have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    linarith
  have hsum2 : L/2 ≤ H (D.cut D.b) := by
    have h1 : s ≤ (D.cut D.b:ℕ) := by
      have : (J:ℝ) ≤ (D.cut D.b:ℕ) := Nat.cast_le.mpr hbJ
      nlinarith
    have h2 := log_le_H (D.cut D.b)
    have h3 : log s ≤ log ((D.cut D.b:ℕ)+1:ℝ) := log_le_log hs0 (by linarith)
    rw [hs,log_sqrt hm0.le,← hL] at h3
    linarith
  refine ⟨D,rfl,rfl,rfl,hc0,hratio,hbJ,hbL,?_,?_⟩
  · unfold Plan.deepL
    rw [hc0,div_le_div_iff₀ (by norm_num) (by positivity)]
    have h1 : (v:ℝ)^2/k ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact (pow_le_pow_left₀ hv'.le hvL 2).trans (hL2.trans hk1)
    have h2 : (1+2*ξ)*H (D.cut D.b) ≤ (1+2*ξ)*(L/2+log L+3) :=
      mul_le_mul_of_nonneg_left hsum (by linarith)
    have h3 : (1/(k:ℝ)+(1+2*ξ)/(v:ℝ)^2*H (D.cut D.b))*(8*(v:ℝ)^2) =
        8*((v:ℝ)^2/k+(1+2*ξ)*H (D.cut D.b)) := by field_simp
    rw [h3]; linarith
  · unfold Plan.deepL
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : 1*(L/2) ≤ (1+2*ξ)*H (D.cut D.b) :=
      mul_le_mul (by linarith) hsum2 (by positivity) (by linarith)
    have h3 : (1/(D.cut 0:ℝ)+(1+2*ξ)/(v:ℝ)^2*H (D.cut D.b))*(8*(v:ℝ)^2) =
        8*(v:ℝ)^2*(1/(D.cut 0:ℝ))+8*((1+2*ξ)*H (D.cut D.b)) := by field_simp
    rw [h3]
    have : 0 ≤ 8*(v:ℝ)^2*(1/(D.cut 0:ℝ)) := by positivity
    linarith

/-- Demand on the number of draws, relative to the mass. -/
def demand (u n v C : ℝ) : ℝ := 1+v^2/u+v^2*C/u+v^4*C^2/(u*(n+1))

theorem demand_parts {u n v C : ℝ} (hu : 0 < u) (hn : 0 ≤ n) (hC : 0 ≤ C) :
    1 ≤ demand u n v C ∧ v^2/u ≤ demand u n v C ∧ 1+v^2*C/u ≤ demand u n v C ∧
      1+v^4*C^2/(u*(n+1)) ≤ demand u n v C := by
  have h1 : 0 ≤ v^2/u := by positivity
  have h2 : 0 ≤ v^2*C/u := by positivity
  have h3 : 0 ≤ v^4*C^2/(u*(n+1)) := by positivity
  unfold demand
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- The constant in front of the demand. -/
def factor (ξ : ℝ) : ℝ := 64+19584/ξ^2

theorem factor_parts {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/2) :
    64 ≤ factor ξ ∧ 24/ξ ≤ factor ξ ∧ 19584/ξ^2 ≤ factor ξ := by
  have h0 : 0 < 19584/ξ^2 := by positivity
  have h1 : 24/ξ ≤ 24/ξ^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have h2 : 24/ξ^2 ≤ 19584/ξ^2 := by gcongr; norm_num
  unfold factor
  exact ⟨by linarith,by linarith,by linarith⟩

theorem demand_bounds {b u n v C w ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/2) (hu : 0 < u) (hn : 0 ≤ n)
    (hC : 0 ≤ C) (hb0 : 0 ≤ b) (hw : 1/4 ≤ w) (hb : b ≤ 24*v^2/ξ*w) :
    24*v^2/(ξ*u) ≤ factor ξ*demand u n v C ∧ b/u ≤ 24*v^2/(ξ*u)*w ∧
      1+b*C/u ≤ factor ξ*demand u n v C*w ∧
      4+34*(b*C)^2/(u*(n+1)) ≤ factor ξ*demand u n v C*w^2 := by
  obtain ⟨a0,a1,a2,a3⟩ := demand_parts (v:=v) hu hn hC
  obtain ⟨f0,f1,f2⟩ := factor_parts hξ hξ1
  set Φ := demand u n v C
  set N := factor ξ
  have hN : 0 < N := by linarith
  have hw0 : 0 < w := by linarith
  have r3 : b/u ≤ 24*v^2/(ξ*u)*w := by
    rw [div_le_iff₀ hu]
    refine hb.trans_eq ?_
    field_simp
  refine ⟨?_,r3,?_,?_⟩
  · calc 24*v^2/(ξ*u) = 24/ξ*(v^2/u) := by field_simp
      _ ≤ _ := mul_le_mul f1 a1 (by positivity) hN.le
  · have h1 : b*C/u ≤ 24*v^2/(ξ*u)*w*C := by
      calc b*C/u = b/u*C := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right r3 hC
    have h2 : 4+24*v^2/(ξ*u)*C ≤ N*Φ := by
      calc _ = 4*1+24/ξ*(v^2*C/u) := by field_simp
        _ ≤ N*1+N*(v^2*C/u) := by gcongr; linarith
        _ = N*(1+v^2*C/u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a2 hN.le
    calc _ ≤ 4*w+24*v^2/(ξ*u)*w*C := by linarith
      _ = (4+24*v^2/(ξ*u)*C)*w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hw0.le
  · have h1 : (b*C)^2 ≤ (24*v^2/ξ*w*C)^2 := by gcongr
    have h0 : 4 ≤ 64*w^2 := by nlinarith
    calc _ ≤ 64*w^2+34*(24*v^2/ξ*w*C)^2/(u*(n+1)) := add_le_add h0 (by gcongr)
      _ = (64*1+19584/ξ^2*(v^4*C^2/(u*(n+1))))*w^2 := by field_simp; ring
      _ ≤ (N*1+N*(v^4*C^2/(u*(n+1))))*w^2 := by gcongr
      _ = N*(1+v^4*C^2/(u*(n+1)))*w^2 := by ring
      _ ≤ _ := by gcongr

/-- Both groups of draws fit into T. -/
theorem draws_fit {Z Y l ε : ℝ} {T : ℕ} (hZ : 0 < Z) (hZY : Z ≤ Y) (hl : 1 ≤ l) (hY : 1 ≤ Y)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hT : (3/ε^2+2)*(l*Y) ≤ T) :
    ⌈Z*l/ε⌉₊+⌈2*Y*l/ε^2⌉₊ ≤ T := by
  have hl0 : 0 < l := by linarith
  have hY0 : 0 < Y := by linarith
  have hK2 : (⌈Z*l/ε⌉₊:ℝ) < Z*l/ε+1 := Nat.ceil_lt_add_one (by positivity)
  have hU2 : (⌈2*Y*l/ε^2⌉₊:ℝ) < 2*Y*l/ε^2+1 := Nat.ceil_lt_add_one (by positivity)
  have h1 : Z*l/ε ≤ Y*l/ε^2 := by
    have h2 : Z*l/ε ≤ Y*l/ε := by gcongr
    exact h2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
  have h2 : ((⌈Z*l/ε⌉₊+⌈2*Y*l/ε^2⌉₊:ℕ):ℝ) ≤ T := by
    push_cast
    refine le_trans ?_ hT
    have h4 : 1 ≤ l*Y := one_le_mul_of_one_le_of_one_le hl hY
    have e : Y*l/ε^2+2*Y*l/ε^2 = 3/ε^2*(l*Y) := by ring
    linarith
  exact_mod_cast h2

theorem pilot_small {L l v u ξ ε : ℝ} (hξ : 0 < ξ) (hε : 0 < ε) (hL : 4 ≤ L) (hl : 1 ≤ l)
    (hv : 0 < v) (hvL : v ≤ L) (hu : 0 < u) (huL : u ≤ L) (hg : (24/ξ/ε+1)/L ≤ ε) :
    1/L^4*⌈24*v^2/(ξ*u)*l/ε⌉₊*u ≤ ε*l := by
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < l := by linarith
  have hK2 : (⌈24*v^2/(ξ*u)*l/ε⌉₊:ℝ) < 24*v^2/(ξ*u)*l/ε+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have e1 : 24*v^2/(ξ*u)*l/ε*u = 24/ξ/ε*v^2*l := by field_simp
  have h2 : (⌈24*v^2/(ξ*u)*l/ε⌉₊:ℝ)*u ≤ (24/ξ/ε+1)*L^2*l := by
    have h5 := pow_le_pow_left₀ hv.le hvL 2
    have h7 : L ≤ L^2 := by nlinarith
    have h6 : u ≤ L^2*l := huL.trans (h7.trans (le_mul_of_one_le_right (by positivity) hl))
    calc _ ≤ (24*v^2/(ξ*u)*l/ε+1)*u := mul_le_mul_of_nonneg_right hK2.le hu.le
      _ = 24/ξ/ε*v^2*l+u := by rw [add_mul,e1,one_mul]
      _ ≤ 24/ξ/ε*L^2*l+L^2*l := by gcongr
      _ = _ := by ring
  calc _ = 1/L^4*(⌈24*v^2/(ξ*u)*l/ε⌉₊*u) := by ring
    _ ≤ 1/L^4*((24/ξ/ε+1)*L^2*l) := by gcongr
    _ = (24/ξ/ε+1)/L*(1/L)*l := by field_simp
    _ ≤ ε*1*l := by
        gcongr
        rw [div_le_one hL0]; linarith
    _ = _ := by ring

/-- The cover for a plan and a mass l with l² = m w. -/
theorem cover_choice {m T d v : ℕ} [NeZero m] (D : Plan m) {ξ ε C Y Z l : ℝ} (hξ : 0 < ξ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hv0 : 0 < v) (hv : v ≤ D.n+1) (hd : D.h+D.u+D.n ≤ d)
    (hdL : ((D.h+D.u+D.n:ℕ):ℝ) ≤ log m) (g2 : 4 ≤ log (m:ℝ)) (g7 : (24/ξ/ε+1)/log m ≤ ε)
    (hc0 : D.cut 0 = ⌈(log (m:ℝ))^10⌉₊)
    (hratio : ∀ i < D.b, (D.cut (i+1):ℝ) ≤ (1+2*ξ)*D.cut i) (hC : 0 ≤ C)
    (hb : ∀ i ≤ D.n, |bern D.n v i| ≤ C/((i:ℝ)+1)) (hw0 : 0 < V (D.deepL (1+2*ξ) v))
    (hl1 : 1 ≤ l) (hl2 : l^2 = m*V (D.deepL (1+2*ξ) v)) (hY1 : 1 ≤ Y)
    (hZ : Z = 24*(v:ℝ)^2/(ξ*D.u)) (r0 : Z ≤ Y) (r3 : (D.b:ℝ)/D.u ≤ Z*V (D.deepL (1+2*ξ) v))
    (r2 : 1+D.b*C/D.u ≤ Y*V (D.deepL (1+2*ξ) v))
    (r1 : 4+34*(D.b*C)^2/(D.u*(D.n+1)) ≤ Y*V (D.deepL (1+2*ξ) v)^2)
    (hT : (3/ε^2+2)*(l*Y) ≤ T) :
    Covered T m (perDraw d) ((2+4*ε)*l) (ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)) := by
  have hu := D.draw
  have hu' : (0:ℝ) < D.u := Nat.cast_pos.mpr hu
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr hv0
  have hvL : (v:ℝ) ≤ log m := le_trans (Nat.cast_le.mpr (by omega)) hdL
  have huL : (D.u:ℝ) ≤ log m := le_trans (Nat.cast_le.mpr (by omega)) hdL
  have hl0 : 0 < l := by linarith
  have hY0 : 0 < Y := by linarith
  have hZ0 : 0 < Z := by rw [hZ]; positivity
  have hKU : ⌈Z*l/ε⌉₊+⌈2*Y*l/ε^2⌉₊ ≤ T := draws_fit hZ0 r0 hl1 hY1 hε hε1 hT
  have hsmall := pilot_small hξ hε g2 hl1 hv' hvL hu' huL g7
  rw [← hZ] at hsmall
  have hK0 : 0 < ⌈Z*l/ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hU0 : 0 < ⌈2*Y*l/ε^2⌉₊ := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨p1,p2⟩ := probe_price (M:=m) (K:=⌈Z*l/ε⌉₊) (U:=⌈2*Y*l/ε^2⌉₊) hw0 hl0 hl2 hε hε1 hY0 hZ0
    r1 r2 r3 (Nat.le_ceil _) (Nat.le_ceil _)
  generalize ⌈Z*l/ε⌉₊ = K at *
  generalize ⌈2*Y*l/ε^2⌉₊ = U at *
  have hvτ : (v:ℝ)^2 ≤ 3*(1/(log (m:ℝ))^4)*D.cut 0 := by
    rw [hc0]
    generalize log (m:ℝ) = L at *
    have hL0 : 0 < L := by linarith
    have h1 : L^2 ≤ 1/L^4*L^10 := by
      have : 1/L^4*L^10 = L^6 := by field_simp
      rw [this]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : 1/L^4*L^10 ≤ 1/L^4*⌈L^10⌉₊ :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)
    have h3 := pow_le_pow_left₀ hv'.le hvL 2
    have h4 : 0 ≤ 1/L^4*(⌈L^10⌉₊:ℝ) := by positivity
    linarith
  have hL0 : 0 < log (m:ℝ) := by linarith
  have hcov := D.probe_cover (T:=T) (limit:=perDraw d) (v:=v) (K:=K) (U:=U)
    (η:=ε/(Y*V (D.deepL (1+2*ξ) v))) (l:=l)
    (τ:=1/(log (m:ℝ))^4) (ρ:=1+2*ξ) (C:=C) hl0 (by positivity) hK0 hU0 hKU hC (by positivity)
    (by linarith) hv0 hv hb hvτ hratio p1 perDraw_none ⟨0,by omega⟩ (perDraw_one (by omega) _)
    (fun ξ j => by
      dsimp only
      split
      · exact (D.asked_card _).trans hd
      · simp)
  refine hcov.mono ?_ subset_rfl
  have h2 : (D.b:ℝ)/(D.u*K) = D.b/D.u/K := by rw [div_div]
  rw [h2]
  calc _ ≤ l+ε*l+(1+5/2*ε)*l := add_le_add (add_le_add le_rfl hsmall) p2
    _ = (2+7/2*ε)*l := by ring
    _ ≤ (2+4*ε)*l := by gcongr; linarith

/-- First and deep ranks at cost close to 2√(m V). -/
theorem deep_upper {ξ ε : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/2) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ N : ℝ, 0 < N ∧ ∀ᶠ m : ℕ in atTop, ∀ (T d h u n v : ℕ) (C : ℝ), 0 < u → 0 < v → v ≤ n+1 →
      h+u+n ≤ d → ((h+u+n:ℕ):ℝ) ≤ log m → 0 ≤ C → (∀ i ≤ n, |bern n v i| ≤ C/((i:ℝ)+1)) →
      N*(√((m:ℝ)*V ((1+3*ξ)*log m/(8*(v:ℝ)^2)))*demand u n v C) ≤ T →
      Covered T m (perDraw d) ((2+4*ε)*√((m:ℝ)*V ((1+3*ξ)*log m/(8*(v:ℝ)^2))))
        (ranksIn m 0 h ∪ ranksIn m ⌈(log (m:ℝ))^10⌉₊ ⌈√(m:ℝ)*log m⌉₊) := by
  obtain ⟨f0,_,_⟩ := factor_parts hξ hξ1
  have hF : 0 < factor ξ := by linarith
  refine ⟨(3/ε^2+2)*factor ξ,by positivity,?_⟩
  filter_upwards [growth ξ ε hξ hε] with m hg
  obtain ⟨g1,g2,g3,g4,g5,g6,g7⟩ := hg
  intro T d h u n v C hu hv0 hv hd hdL hC hb hT
  obtain ⟨D,rfl,rfl,rfl,hc0,hratio,hbJ,hbL,hd1,hd2⟩ := plan_large hξ hξ1 hu hv0 hv hdL g1 g2 g3 g4 g5 g6
  have hL0 : 0 < log (m:ℝ) := by linarith
  have hs0 : 0 < √(m:ℝ) := by linarith
  have hm0 : (0:ℝ) < m := sqrt_pos.mp hs0
  have : NeZero m := ⟨(Nat.cast_pos.mp hm0).ne'⟩
  have hm1 : (4:ℝ) ≤ m := by nlinarith [mul_self_sqrt hm0.le]
  have hu' : (0:ℝ) < D.u := Nat.cast_pos.mpr hu
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr hv0
  have hLd : 0 ≤ D.deepL (1+2*ξ) v := le_trans (by positivity) hd2
  have hw1 : 1/4 ≤ V (D.deepL (1+2*ξ) v) := value_lower hLd
  have hw2 : log m/(8*(v:ℝ)^2) ≤ V (D.deepL (1+2*ξ) v) := hd2.trans (value_ge _)
  have hw3 := value_mono hd1
  have hl2 : √((m:ℝ)*V (D.deepL (1+2*ξ) v))^2 = m*V (D.deepL (1+2*ξ) v) := sq_sqrt (by positivity)
  have hll : √((m:ℝ)*V (D.deepL (1+2*ξ) v)) ≤ √((m:ℝ)*V ((1+3*ξ)*log m/(8*(v:ℝ)^2))) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left hw3 hm0.le)
  have hl1 : 1 ≤ √((m:ℝ)*V (D.deepL (1+2*ξ) v)) := one_le_sqrt.mpr (by nlinarith)
  have hbw : (D.b:ℝ) ≤ 24*(v:ℝ)^2/ξ*V (D.deepL (1+2*ξ) v) := by
    refine hbL.trans ?_
    calc 3*log m/ξ = 24*(v:ℝ)^2/ξ*(log m/(8*(v:ℝ)^2)) := by field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hw2 (by positivity)
  obtain ⟨r0,r3,r2,r1⟩ := demand_bounds (n:=D.n) (C:=C) hξ hξ1 hu' (Nat.cast_nonneg _) hC
    (Nat.cast_nonneg _) hw1 hbw
  obtain ⟨a0,_,_,_⟩ := demand_parts (v:=(v:ℝ)) hu' (Nat.cast_nonneg D.n) hC
  have hY1 : 1 ≤ factor ξ*demand D.u D.n v C := one_le_mul_of_one_le_of_one_le (by linarith) a0
  have hcov := cover_choice (T:=T) (d:=d) D hξ hε hε1 hv0 hv hd hdL g2 g7 hc0 hratio hC hb
    (by linarith) hl1 hl2 hY1 rfl r0 r3 r2 r1 (by
      refine le_trans ?_ hT
      calc _ ≤ (3/ε^2+2)*(√((m:ℝ)*V ((1+3*ξ)*log m/(8*(v:ℝ)^2)))*(factor ξ*demand D.u D.n v C)) := by
            gcongr
        _ = _ := by ring)
  refine hcov.mono (by gcongr) (union_subset_union_right fun r hr => ?_)
  simp only [ranksIn,mem_filter,mem_univ,true_and] at hr ⊢
  rw [hc0]
  exact ⟨hr.1,hr.2.trans_le hbJ⟩

#print axioms JointRanks.Degree.deep_upper
end JointRanks.Degree
