import MatchUpper
import BudgetLimits

/-! The leading constant of complete draws when reads per draw are limited. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare
variable {ι : Type} {l : Filter ι} {m T d : ι → ℕ}

/-- Consequences of a small matching cost, for real parameters. -/
theorem match_facts {R G L u ε : ℝ} (hR : 1 ≤ R) (hG : 1 ≤ G) (hGL : G ≤ L) (hu : 0 < u)
    (hε : 0 < ε) (hε1 : ε ≤ 1/4) (h : R*L^2 ≤ ε*(G*√G)*u^2) :
    2*√R ≤ u ∧ R/u^2 ≤ √G/√L ∧ 1/u ≤ √G/√L ∧ L/(G*u) ≤ √ε := by
  have hL : 1 ≤ L := hG.trans hGL
  have hL0 : 0 < L := by linarith
  have hG0 : 0 < G := by linarith
  have hsG : 1 ≤ √G := one_le_sqrt.mpr hG
  have hsL : 1 ≤ √L := one_le_sqrt.mpr hL
  have hsGL : √G ≤ √L := sqrt_le_sqrt hGL
  have eG : √G*√G = G := mul_self_sqrt hG0.le
  have eL : √L*√L = L := mul_self_sqrt hL0.le
  have hsLL : √L ≤ L := by nlinarith
  have hGG : G*√G ≤ L^2 := by rw [sq]; exact mul_le_mul hGL (hsGL.trans hsLL) (by positivity) hL0.le
  have h1 : R ≤ ε*u^2 := by
    have : R*L^2 ≤ ε*u^2*L^2 := by nlinarith [mul_le_mul_of_nonneg_left hGG (show 0 ≤ ε*u^2 by positivity)]
    exact le_of_mul_le_mul_right this (by positivity)
  have h2 : R/u^2 ≤ √G*√L/L := by
    rw [div_le_div_iff₀ (by positivity) hL0]
    have e1 : R*L*L ≤ √G*√L*u^2*L := by
      calc R*L*L = R*L^2 := by ring
        _ ≤ ε*(G*√G)*u^2 := h
        _ ≤ 1*(L*√G)*u^2 := by gcongr; linarith
        _ ≤ 1*(L*√G)*u^2*√L := le_mul_of_one_le_right (by positivity) hsL
        _ = _ := by ring
    exact le_of_mul_le_mul_right e1 hL0
  have h2' : R/u^2 ≤ √G/√L := by
    refine h2.trans_eq ?_
    rw [div_eq_div_iff hL0.ne' (by positivity),mul_assoc,eL]
  have h3 : (1/u)^2 ≤ (√G/√L)^2 := by
    rw [div_pow,div_pow,one_pow,sq √G,eG,sq √L,eL,div_le_div_iff₀ (by positivity) hL0,one_mul]
    have e1 : L*L ≤ G*u^2*L := by
      calc L*L ≤ R*L^2 := by nlinarith [mul_le_mul_of_nonneg_right hR (sq_nonneg L)]
        _ ≤ ε*(G*√G)*u^2 := h
        _ ≤ 1*(G*L)*u^2 := by gcongr <;> linarith
        _ = _ := by ring
    exact le_of_mul_le_mul_right e1 hL0
  refine ⟨?_,h2',le_of_sq_le_sq h3 (by positivity),?_⟩
  · have e1 : (2*√R)^2 ≤ u^2 := by
      rw [mul_pow,sq_sqrt (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right hε1 (sq_nonneg u)]
    exact le_of_sq_le_sq e1 hu.le
  · refine le_sqrt_of_sq_le ?_
    rw [div_pow,div_le_iff₀ (by positivity)]
    calc L^2 ≤ R*L^2 := le_mul_of_one_le_left (by positivity) hR
      _ ≤ ε*(G*√G)*u^2 := h
      _ ≤ ε*(G*G)*u^2 := by gcongr; nlinarith
      _ = _ := by ring

/-- The price of the deep block. -/
theorem deep_price {M T t u G L a δ ε : ℝ} (hM : 0 < M) (hT : 0 < T) (ht : 0 < t) (hu : 0 < u)
    (hG : 0 < G) (hL : 0 < L) (ha0 : 0 ≤ a) (ha : a ≤ 2*L) (hδ : 0 < δ)
    (ht1 : 1/t ≤ 2/T + 2*(u*√G)/(√M*L)) (h1 : √M/T*L^2 ≤ ε*(G*√G)*u^2)
    (h2 : L/(G*u) ≤ √ε) (h3 : 32*ε + 32*√ε ≤ δ^3) :
    4*a^2*M^2/(t*u^2*(δ*√(M*G))^2) ≤ δ*√(M*G) := by
  have hsM := sqrt_pos.mpr hM
  have hsG := sqrt_pos.mpr hG
  have eM : √M*√M = M := mul_self_sqrt hM.le
  have eG : √G*√G = G := mul_self_sqrt hG.le
  rw [sqrt_mul hM.le]
  have e1 : 4*a^2*M^2/(t*u^2*(δ*(√M*√G))^2) = 4*a^2*√M/(u^2*δ^2*G*√G)*(1/t)*(√M*√G) := by
    have : M^2 = √M*√M*(√M*√M) := by rw [eM]; ring
    rw [this,show (δ*(√M*√G))^2 = δ^2*(√M*√M)*(√G*√G) by ring,eG]
    field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc 4*a^2*√M/(u^2*δ^2*G*√G)*(1/t) ≤
        4*(2*L)^2*√M/(u^2*δ^2*G*√G)*(2/T + 2*(u*√G)/(√M*L)) := by gcongr
    _ = 32/δ^2*(√M/T*L^2/((G*√G)*u^2)) + 32/δ^2*(L/(G*u)) := by field_simp; ring
    _ ≤ 32/δ^2*ε + 32/δ^2*√ε := by
        have : √M/T*L^2/((G*√G)*u^2) ≤ ε := by
          rw [div_le_iff₀ (by positivity)]; linarith
        gcongr
    _ = (32*ε+32*√ε)/δ^2 := by ring
    _ ≤ δ := by rw [div_le_iff₀ (by positivity)]; linarith

/-- Number of probes in the deep block. -/
theorem deep_count {T : ℕ} (hT : 2 ≤ T) {x : ℝ} (hx : 1 ≤ x) :
    0 < min (T-1) ⌊x⌋₊ ∧ ((min (T-1) ⌊x⌋₊:ℕ):ℝ) ≤ x ∧
      1/((min (T-1) ⌊x⌋₊:ℕ):ℝ) ≤ 2/T + 2*(1/x) := by
  have hf : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have ht : 0 < min (T-1) ⌊x⌋₊ := lt_min (by omega) hf
  have ht' : (0:ℝ) < (min (T-1) ⌊x⌋₊:ℕ) := Nat.cast_pos.mpr ht
  have hT' : (0:ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hx' : 0 < x := by linarith
  refine ⟨ht,(Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hx'.le),?_⟩
  rcases min_choice (T-1) ⌊x⌋₊ with h | h
  · have h1 : (T:ℝ) ≤ 2*(min (T-1) ⌊x⌋₊:ℕ) := by
      have : T ≤ 2*min (T-1) ⌊x⌋₊ := by rw [h]; omega
      exact_mod_cast this
    have h2 : 1/((min (T-1) ⌊x⌋₊:ℕ):ℝ) ≤ 2/T := by
      rw [div_le_div_iff₀ ht' hT']; linarith
    have : 0 ≤ 2*(1/x) := by positivity
    linarith
  · have h1 := Nat.lt_floor_add_one x
    have h2 : x ≤ 2*(min (T-1) ⌊x⌋₊:ℕ) := by
      rw [h]
      have : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hf
      linarith
    have h3 : 1/((min (T-1) ⌊x⌋₊:ℕ):ℝ) ≤ 2*(1/x) := by
      rw [mul_one_div,div_le_div_iff₀ ht' hx']; linarith
    have : 0 ≤ 2/(T:ℝ) := by positivity
    linarith

/-- The hypothesis of Theorem 3(ii) in product form. -/
theorem match_small (hT : ∀ᶠ i in l, 1 ≤ T i) (hR : Tendsto (fun i => √(m i:ℝ)/T i) l atTop)
    (hB : Tendsto (fun i => min (log (m i)) ((√(m i:ℝ)/T i*(log (m i)/d i)^2)^((2:ℝ)/3)) /
      log (√(m i:ℝ)/T i)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, √(m i:ℝ)/T i*(log (m i)/d i)^2 ≤
      ε*(log (√(m i:ℝ)/T i)*√(log (√(m i:ℝ)/T i))) := by
  have hM := real_top (scarcity_field hR)
  have hc : 0 < min 1 (ε^((2:ℝ)/3)) := lt_min one_pos (by positivity)
  filter_upwards [hT,hR.eventually (eventually_gt_atTop 1),hB.eventually (gt_mem_nhds hc),
    hM.eventually (eventually_gt_atTop 1)] with i h1 h2 h3 h4
  have hG := log_pos h2
  have hL := log_pos h4
  set G := log (√(m i:ℝ)/T i)
  set x := √(m i:ℝ)/T i*(log (m i)/d i)^2
  have hx : 0 ≤ x := by positivity
  rw [div_lt_iff₀ hG] at h3
  have h5 : 2*G ≤ log (m i) := by
    have : √(m i:ℝ)/T i ≤ √(m i:ℝ) := div_le_self (sqrt_nonneg _) (by exact_mod_cast h1)
    have := log_le_log (by linarith) this
    rw [log_sqrt (by linarith)] at this
    linarith
  have h6 : x^((2:ℝ)/3) ≤ ε^((2:ℝ)/3)*G := by
    rcases min_choice (log (m i:ℝ)) (x^((2:ℝ)/3)) with h | h
    · exfalso
      rw [h] at h3
      have := mul_le_mul_of_nonneg_right (min_le_left 1 (ε^((2:ℝ)/3))) hG.le
      linarith
    · rw [h] at h3
      exact h3.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hG.le)
  have h7 := rpow_le_rpow (by positivity) h6 (show (0:ℝ) ≤ 3/2 by norm_num)
  rw [← rpow_mul hx,mul_rpow (by positivity) hG.le,← rpow_mul hε.le] at h7
  norm_num at h7
  refine h7.trans_eq ?_
  rw [sqrt_eq_rpow]
  nth_rewrite 2 [← rpow_one G]
  rw [← rpow_add hG]
  norm_num

/-- Powers of log log m are negligible. -/
theorem iterated_small {L : ι → ℝ} (hL : Tendsto L l atTop) :
    Tendsto (fun i => 80*(⌈2*(4*log (L i))⌉₊:ℝ)^9/√(L i)) l (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => log x^9/x^((1:ℝ)/2)) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_rpow_atTop (((9:ℕ):ℝ))
      (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.congr fun x => ?_
    rw [rpow_natCast]
  have h2 := (h1.comp hL).const_mul (80*9^9)
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ h2
  filter_upwards [(tendsto_log_atTop.comp hL).eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_gt_atTop 0)] with i h3 h4
  have h3 : 1 ≤ log (L i) := h3
  set b : ℝ := (⌈2*(4*log (L i))⌉₊:ℝ) with hb
  have h5 : b ≤ 9*log (L i) := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2*(4*log (L i)) by linarith)
    linarith
  have h6 : b^9 ≤ (9*log (L i))^9 := pow_le_pow_left₀ (Nat.cast_nonneg _) h5 9
  simp only [Function.comp]
  rw [← sqrt_eq_rpow,mul_div_assoc',div_le_div_iff_of_pos_right (sqrt_pos.mpr h4)]
  rw [mul_pow] at h6
  linarith

theorem log_square_small (hM : Tendsto (fun i => (m i:ℝ)) l atTop) :
    Tendsto (fun i => log (m i)^2/√(m i:ℝ)) l (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => log x^2/x^((1:ℝ)/2)) atTop (𝓝 0) := by
    refine (isLittleO_log_rpow_rpow_atTop (((2:ℕ):ℝ))
      (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.congr fun x => ?_
    rw [rpow_natCast]
  refine (h1.comp hM).congr fun i => ?_
  simp only [Function.comp,sqrt_eq_rpow]

/-- A cap at √m/2 positions does not change the matching hypothesis. -/
theorem capped {s T d L G ε : ℝ} {u : ℕ} (hs : 4 ≤ s) (hT : 1 ≤ T) (hd : 0 < d) (hG : 1 ≤ G)
    (hε : 0 < ε) (h : s/T*(L/d)^2 ≤ ε*(G*√G)) (hL : L^2/s < ε/16)
    (hu : (u:ℝ) = d ∨ u = ⌊s/2⌋₊) : s/T*L^2 ≤ ε*(G*√G)*(u:ℝ)^2 := by
  have hs0 : 0 < s := by linarith
  have hG0 : 0 < G := by linarith
  rcases hu with hu | hu
  · rw [hu]
    rw [div_pow,mul_div_assoc',div_le_iff₀ (by positivity)] at h
    exact h
  · have h1 : s/4 ≤ u := by
      rw [hu]
      have := Nat.lt_floor_add_one (s/2)
      linarith
    have h2 : L^2 ≤ ε/16*s := by rw [div_lt_iff₀ hs0] at hL; exact hL.le
    have h3 : 1 ≤ G*√G := one_le_mul_of_one_le_of_one_le hG (one_le_sqrt.mpr hG)
    calc s/T*L^2 ≤ s*(ε/16*s) := by gcongr; exact div_le_self hs0.le hT
      _ = ε*1*(s/4)^2 := by ring
      _ ≤ _ := by gcongr

/-- The bound for limited reads, given a rank x where the harmonic rule stops. -/
theorem match_core {m T d u : ℕ} {δ ε x : ℝ} (hT : 2 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hεδ : 32*ε + 32*√ε ≤ δ^3) (hs4 : 4 ≤ √(m:ℝ))
    (hx : 1 ≤ x) (hR : √(m:ℝ)/T ≤ x) {G : ℝ} (hG : 1 ≤ G) (hGL : G ≤ log m) (hLδ : 4 ≤ δ*log m)
    (hs9 : 80*(⌈2*(4*log (log m))⌉₊:ℝ)^9/√(log m) ≤ δ) (hu0 : 0 < u) (hud : u ≤ d)
    (hu1 : 2*(u:ℝ) ≤ √m) (key : √(m:ℝ)/T*(log m)^2 ≤ ε*(G*√G)*(u:ℝ)^2)
    (f1 : 2*√x ≤ u) (f2 : √(m:ℝ)/T/(u:ℝ)^2 ≤ √G/√(log m)) (f3 : 1/(u:ℝ) ≤ √G/√(log m))
    (f4 : log m/(G*u) ≤ √ε) :
    earlyDraw m T d ≤ √((m:ℝ)*H ⌈√x⌉₊) + (2*tailTotal+1)*√m + 5*(δ*√((m:ℝ)*G)) := by
  have hG0 : 0 < G := by linarith
  have hs0 : 0 < √(m:ℝ) := by linarith
  have hm0 : (0:ℝ) < m := sqrt_pos.mp hs0
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm0.le
  have hm4 : (4:ℝ) ≤ m := by nlinarith
  have hT0 : (0:ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr hu0
  set L := log (m:ℝ) with hLdef
  have hL4 : 4 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have hsR : 1 ≤ √x := one_le_sqrt.mpr hx
  set h := ⌈√x⌉₊ with hh
  have hh0 : 0 < h := Nat.ceil_pos.mpr (by linarith)
  have hhu : h ≤ u := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ √x by linarith)).le
    have : (h:ℝ) ≤ u := by linarith
    exact_mod_cast this
  set a := ⌈L⌉₊ with ha
  have ha1 : L ≤ a := Nat.le_ceil _
  have ha2 : (a:ℝ) ≤ 2*L := by
    have := (Nat.ceil_lt_add_one hL0.le).le; linarith
  have ha0 : 0 < a := Nat.ceil_pos.mpr hL0
  have ha3 : √(m:ℝ) ≤ 2^a := by
    have h1 := four_pow_ge (G:=L/2) (by linarith)
    rw [show 2*(L/2) = L by ring,pow_add] at h1
    have h2 : rexp (L/2) = √(m:ℝ) := by
      rw [hLdef,← log_sqrt hm0.le,exp_log hs0]
    rw [h2] at h1
    linarith
  have hsG0 : 0 < √G := sqrt_pos.mpr hG0
  have hsGL : √G ≤ L := by
    have : √G ≤ G := sqrt_le_iff.mpr ⟨hG0.le,by nlinarith⟩
    linarith
  have hx1 : 1 ≤ √(m:ℝ)*L/(u*√G) := by
    rw [one_le_div (by positivity)]
    exact mul_le_mul (by linarith) hsGL hsG0.le hs0.le
  obtain ⟨t0,t1,t2⟩ := deep_count hT hx1
  set t := min (T-1) ⌊√(m:ℝ)*L/(u*√G)⌋₊ with ht
  have htT : t+1 ≤ T := by
    have : t ≤ T-1 := min_le_left _ _
    omega
  have hE : √((m:ℝ)*G) = √m*√G := sqrt_mul hm0.le _
  have hW : 0 < √((m:ℝ)*G) := sqrt_pos.mpr (mul_pos hm0 hG0)
  set s := ⌈2*(4*log L)⌉₊
  have c1 : √(m:ℝ)/T ≤ (h:ℝ)^2 := by
    calc √(m:ℝ)/T ≤ x := hR
      _ = √x^2 := (sq_sqrt (by linarith)).symm
      _ ≤ (h:ℝ)^2 := pow_le_pow_left₀ (by linarith) (Nat.le_ceil _) 2
  have c2 : (t:ℝ)*u*(δ*√((m:ℝ)*G)) ≤ a*m := by
    rw [hE]
    calc (t:ℝ)*u*(δ*(√m*√G)) ≤ √(m:ℝ)*L/(u*√G)*u*(1*(√m*√G)) := by gcongr
      _ = √(m:ℝ)*√m*L := by field_simp
      _ = m*L := by rw [hss]
      _ ≤ m*a := by gcongr
      _ = _ := by ring
  have c3 : 4*(a:ℝ)^2*m ≤ 2^s*(δ*√((m:ℝ)*G))^2 := by
    rw [mul_pow,sq_sqrt (by positivity)]
    have h1 := four_pow_ge (G:=4*log L) (mul_nonneg (by norm_num) (log_nonneg (by linarith)))
    have h2 : rexp (4*log L) = L^4 := by
      rw [show 4*log L = ((4:ℕ):ℝ)*log L by norm_num,exp_nat_mul,exp_log hL0]
    rw [h2,pow_add] at h1
    have h3 : L^4 ≤ 2^s := by linarith
    calc 4*(a:ℝ)^2*m ≤ 4*(2*L)^2*m := by gcongr
      _ = 4^2*L^2*m := by ring
      _ ≤ (δ*L)^2*L^2*m := by gcongr
      _ = L^4*(δ^2*(m*1)) := by ring
      _ ≤ _ := by gcongr
  have main := match_upper (m:=m) (T:=T) (d:=d) (by exact_mod_cast hm4) hT hh0 c1 hhu hud hu1 ha0
    ha3 t0 htT (E:=δ*√((m:ℝ)*G)) (by positivity) c2 c3
  have p4 := deep_price (M:=m) (T:=T) (t:=t) (u:=u) (G:=G) (L:=L) (a:=a) (δ:=δ) (ε:=ε)
    hm0 hT0 (Nat.cast_pos.mpr t0) hu' hG0 hL0 (Nat.cast_nonneg _) ha2 hδ0
    (by refine t2.trans_eq ?_; rw [one_div_div]; ring) key f4 hεδ
  have p2 : 40*(s:ℝ)^9*(√(m:ℝ)/T/(u:ℝ)^2 + 1/u)*√(m:ℝ) ≤ δ*√((m:ℝ)*G) := by
    rw [hE]
    calc 40*(s:ℝ)^9*(√(m:ℝ)/T/(u:ℝ)^2 + 1/u)*√(m:ℝ) ≤
          40*(s:ℝ)^9*(√G/√L+√G/√L)*√(m:ℝ) := by gcongr
      _ = 80*(s:ℝ)^9/√L*(√(m:ℝ)*√G) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs9 (by positivity)
  linarith

/-- The bound for limited reads with every constant fixed. -/
theorem match_finite {m T d u : ℕ} {δ ε : ℝ} (hT : 2 ≤ T) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1/4) (hεδ : 32*ε + 32*√ε ≤ δ^3) (hs4 : 4 ≤ √(m:ℝ))
    (hR : 1 ≤ √(m:ℝ)/T) {G : ℝ} (hG : 1 ≤ G) (hGL : G ≤ log m) (hLδ : 4 ≤ δ*log m)
    (hs9 : 80*(⌈2*(4*log (log m))⌉₊:ℝ)^9/√(log m) ≤ δ) (hu0 : 0 < u) (hud : u ≤ d)
    (hu1 : 2*(u:ℝ) ≤ √m) (key : √(m:ℝ)/T*(log m)^2 ≤ ε*(G*√G)*(u:ℝ)^2) :
    earlyDraw m T d ≤ √((m:ℝ)*H ⌈√(√(m:ℝ)/T)⌉₊) + (2*tailTotal+1)*√m + 5*(δ*√((m:ℝ)*G)) := by
  have hR0 : 0 < (u:ℝ) := Nat.cast_pos.mpr hu0
  obtain ⟨f1,f2,f3,f4⟩ := match_facts hR hG hGL hR0 hε hε1 key
  exact match_core hT hδ0 hδ1 hεδ hs4 hR le_rfl hG hGL hLδ hs9 hu0 hud hu1 key f1 f2 f3 f4

/-- Theorem 3(ii). -/
theorem limited_draws_any (hT : ∀ᶠ i in l, 2 ≤ T i) (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hR : Tendsto (fun i => √(m i:ℝ)/T i) l atTop)
    (hB : Tendsto (fun i => min (log (m i)) ((√(m i:ℝ)/T i*(log (m i)/d i)^2)^((2:ℝ)/3)) /
      log (√(m i:ℝ)/T i)) l (𝓝 0)) {S : ι → ℝ}
    (hS : ∀ᶠ i in l, drawCost (m i) (T i) (d i) ≤ S i ∧ S i ≤ earlyDraw (m i) (T i) (d i)) :
    Tendsto (fun i => S i/√((m i:ℝ)/2*log (√(m i:ℝ)/T i))) l (𝓝 1) := by
  have hm := scarcity_field hR
  have hM := real_top hm
  let G (i : ι) : ℝ := log (√(m i:ℝ)/T i)
  let L (i : ι) : ℝ := log (m i)
  have hG : Tendsto G l atTop := tendsto_log_atTop.comp hR
  have hL : Tendsto L l atTop := tendsto_log_atTop.comp hM
  have hrt : Tendsto (fun i => √(m i:ℝ)) l atTop := tendsto_sqrt_atTop.comp hM
  have hG2 : Tendsto (fun i => G i/2) l atTop := hG.atTop_div_const (by norm_num)
  have he (i) : (m i:ℝ)/2*G i = (m i:ℝ)*(G i/2) := by ring
  change Tendsto (fun i => S i/√((m i:ℝ)/2*G i)) l (𝓝 1)
  simp only [he]
  refine ratio_one ?_ (fun c hc => ?_) fun c hc => ?_
  · filter_upwards [hM.eventually (eventually_ge_atTop 1),
      hG2.eventually (eventually_gt_atTop 0)] with i h1 h2
    exact sqrt_pos.mpr (mul_pos (by linarith) h2)
  · filter_upwards [many_lower hR hc,hm.eventually (eventually_gt_atTop 0),hS] with i h1 h2 h3
    exact (h1.trans (sampleCost_le h2)).trans h3.1
  -- the constants
  obtain ⟨δ,hδ0,hδ1,hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 16*δ ≤ c-1 :=
    ⟨min 1 ((c-1)/16),lt_min one_pos (by linarith),min_le_left _ _,by
      have := min_le_right 1 ((c-1)/16); linarith⟩
  obtain ⟨ε,hε0,hε2,hε3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/4 ∧ 32*ε + 32*√ε ≤ δ^3 := by
    have h1 : δ^3 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    have h2 : 0 < δ^3 := by positivity
    refine ⟨(δ^3/64)^2,by positivity,by nlinarith,?_⟩
    rw [sqrt_sq (by positivity)]
    nlinarith
  have hroot : Tendsto (fun i => (2*tailTotal+1+√2)/√(G i/2)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hG2)
  filter_upwards [hT,hd,hR.eventually (eventually_ge_atTop 1),hG.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop (4/δ)),match_small (hT.mono fun i h => by omega) hR hB hε0,
    (iterated_small hL).eventually (gt_mem_nhds hδ0),
    (log_square_small hM).eventually (gt_mem_nhds (show 0 < ε/16 by positivity)),
    hrt.eventually (eventually_ge_atTop 4),
    hroot.eventually (gt_mem_nhds hδ0),hS] with i a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2
  have hG0 : 0 < G i := by linarith
  have hs0 : 0 < √(m i:ℝ) := by linarith
  have hm0 : (0:ℝ) < m i := sqrt_pos.mp hs0
  have hss : √(m i:ℝ)*√(m i) = m i := mul_self_sqrt hm0.le
  have hT1 : (1:ℝ) ≤ T i := by exact_mod_cast (by omega : 1 ≤ T i)
  have hGL : G i ≤ L i := by
    have h1 : √(m i:ℝ)/T i ≤ m i := (div_le_self hs0.le hT1).trans (by nlinarith)
    exact log_le_log (by linarith) h1
  have hu1 : 2*((min (d i) ⌊√(m i:ℝ)/2⌋₊:ℕ):ℝ) ≤ √(m i) := by
    have := (Nat.cast_le (α:=ℝ).mpr (min_le_right (d i) ⌊√(m i:ℝ)/2⌋₊)).trans
      (Nat.floor_le (by linarith))
    linarith
  have key := capped (u:=min (d i) ⌊√(m i:ℝ)/2⌋₊) a9 hT1 (Nat.cast_pos.mpr a2) a4 hε0 a6 a8
    ((min_choice (d i) ⌊√(m i:ℝ)/2⌋₊).imp (fun h => by rw [h]) id)
  have main := match_finite a1 hδ0 hδ1 hε0 hε2 hε3 a9 a3 a4 hGL
    (by rw [div_le_iff₀ hδ0] at a5; linarith) a7.le
    (lt_min a2 (Nat.floor_pos.mpr (by linarith))) (min_le_left _ _) hu1 key
  have p1 : √((m i:ℝ)*H ⌈√(√(m i:ℝ)/T i)⌉₊) + (2*tailTotal+1)*√(m i:ℝ) ≤
      √((m i:ℝ)*(G i/2)) + δ*√((m i:ℝ)*(G i/2)) :=
    head_bound hm0.le (by linarith) (H_root a3) b1.le
  have p5 : √((m i:ℝ)*G i) ≤ 2*√((m i:ℝ)*(G i/2)) := by
    rw [show 2*√((m i:ℝ)*(G i/2)) = √(4*((m i:ℝ)*(G i/2))) by
      rw [sqrt_mul (by norm_num) ((m i:ℝ)*(G i/2)),show (4:ℝ) = 2^2 by norm_num,
        sqrt_sq (by norm_num)]]
    refine sqrt_le_sqrt ?_
    nlinarith [mul_pos hm0 hG0]
  have hW := sqrt_nonneg ((m i:ℝ)*(G i/2))
  have p6 := mul_le_mul_of_nonneg_left p5 hδ0.le
  have p7 := mul_le_mul_of_nonneg_right hδ2 hW
  have p8 := mul_nonneg hδ0.le hW
  linarith [b2.2]

theorem limited_draws (hT : ∀ᶠ i in l, 2 ≤ T i) (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hR : Tendsto (fun i => √(m i:ℝ)/T i) l atTop)
    (hB : Tendsto (fun i => min (log (m i)) ((√(m i:ℝ)/T i*(log (m i)/d i)^2)^((2:ℝ)/3)) /
      log (√(m i:ℝ)/T i)) l (𝓝 0)) :
    Tendsto (fun i => drawCost (m i) (T i) (d i)/√((m i:ℝ)/2*log (√(m i:ℝ)/T i))) l (𝓝 1) :=
  limited_draws_any hT hd hR hB (((scarcity_field hR).eventually_gt_atTop 0).mono fun _ h =>
    ⟨le_rfl,draw_early h⟩)

#print axioms JointRanks.Reading.limited_draws
end JointRanks.Reading
