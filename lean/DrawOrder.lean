import MatchLimits
import DiluteLower
import UniformOrder

/-! The order of the distortion for a limit on every draw, when repeated names
decide it. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare

/-- Cost of seeing repeated names. -/
def matchCost (m T d : ℕ) : ℝ := min (log m) ((√(m:ℝ)/T*(log m/d)^2)^((2:ℝ)/3))
/-- Number of draws after which more draws help only logarithmically. -/
def turning (m d : ℕ) : ℝ := √((m:ℝ)*(log m/d))
/-- The function in Theorem 4. -/
def front (m T d : ℕ) : ℝ :=
  max 1 (max (log⁺ (√(m:ℝ)/T)) (max (matchCost m T d)
    (max (log m/d/d) (log m/d/(1+log⁺ (T/turning m d))))))
/-- The part of the front that the rule from matches attains. -/
def matchFront (m T d : ℕ) : ℝ :=
  max 1 (max (log⁺ (√(m:ℝ)/T)) (max (matchCost m T d) (log m/d)))

variable {m T d : ℕ}

theorem log_nat (m : ℕ) : 0 ≤ log (m:ℝ) := log_natCast_nonneg m

theorem matchCost_le (m T d : ℕ) : matchCost m T d ≤ log m := min_le_left _ _
theorem matchCost_nonneg (m T d : ℕ) : 0 ≤ matchCost m T d :=
  le_min (log_nat m) (by positivity)

theorem scarcity_log (hm : 0 < m) (hT : 0 < T) : log⁺ (√(m:ℝ)/T) ≤ log m := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hT
  rw [← posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hm1)]
  refine posLog_le_posLog (by positivity) ((div_le_self (sqrt_nonneg _) hT1).trans ?_)
  exact sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩

theorem matchFront_le (hm : 0 < m) (hT : 0 < T) (hd : 0 < d) : matchFront m T d ≤ 1+log m := by
  have h0 := log_nat m
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  unfold matchFront
  refine max_le (by linarith) (max_le ?_ (max_le ?_ ?_))
  · linarith [scarcity_log hm hT]
  · linarith [matchCost_le m T d]
  · linarith [div_le_self h0 hd1]

theorem front_le_match (hd : 0 < d) : front m T d ≤ matchFront m T d := by
  have h0 := log_nat m
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hq : 0 ≤ log (m:ℝ)/d := by positivity
  unfold front matchFront
  refine max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (max_le ?_ ?_)))
  · exact div_le_self hq hd1
  · exact div_le_self hq (by linarith [posLog_nonneg (x:=(T:ℝ)/turning m d)])

theorem one_le_front (m T d : ℕ) : 1 ≤ front m T d := le_max_left _ _
theorem one_le_matchFront (m T d : ℕ) : 1 ≤ matchFront m T d := le_max_left _ _

/-- A single harmonic read. -/
theorem single_read (hm : 8 ≤ m) (hT : 0 < T) (hd : 0 < d) :
    earlyDraw m T d ≤ 3*√((m:ℝ)*log m) := by
  have hm0 : 0 < m := by omega
  have hm' : (8:ℝ) ≤ m := by exact_mod_cast hm
  have h1 : earlyDraw m T d ≤ _ := read_order hm0 hT (perDraw_none (T:=T) (m:=m) (d:=d)) fun r => perDraw_one hd ⟨0,hT⟩ r
  have hl : 1 ≤ log (m:ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]
    have e1 := add_one_le_exp (-(1/2):ℝ)
    have e2 : rexp (-(1/2):ℝ) * rexp (1/2) = 1 := by rw [← exp_add]; norm_num
    have e3 := exp_pos (1/2)
    have e4 : rexp (1/2) ≤ 2 := by nlinarith
    have e5 : rexp 1 = rexp (1/2) * rexp (1/2) := by rw [← exp_add]; norm_num
    rw [e5]; nlinarith
  have hs1 : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by linarith)
  have hH : H ⌈√(m:ℝ)⌉₊ ≤ 4*log m := by
    refine (H_le_log _).trans ?_
    have h2 : (⌈√(m:ℝ)⌉₊:ℝ) ≤ m := by
      have h3 := (Nat.ceil_lt_add_one (sqrt_nonneg (m:ℝ))).le
      have h4 : √(m:ℝ) ≤ m/2 := sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
      linarith
    have h5 := log_le_log (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))) h2
    linarith
  have h6 : √((m:ℝ)*H ⌈√(m:ℝ)⌉₊) ≤ 2*√((m:ℝ)*log m) := by
    rw [two_root]
    refine sqrt_le_sqrt ?_
    nlinarith
  have h7 : √(m:ℝ) ≤ √((m:ℝ)*log m) := sqrt_le_sqrt (le_mul_of_one_le_right (by linarith) hl)
  linarith

/-- Consequences of a bounded matching cost, for real parameters. -/
theorem order_facts {R G L u ε : ℝ} (_hR : 0 ≤ R) (hG : 1 ≤ G) (hGL : G ≤ L) (hu : 0 < u)
    (hε : ε ≤ 1/4) (hε1 : √ε ≤ 1/2) (key : R*L^2 ≤ ε*(G*√G)*u^2) (f4 : L/(G*u) ≤ √ε) :
    2*√(max 1 R) ≤ u ∧ R/u^2 ≤ √G/√L ∧ 1/u ≤ √G/√L := by
  have hG0 : 0 < G := by linarith
  have hL0 : 0 < L := by linarith
  have hsG : 1 ≤ √G := one_le_sqrt.mpr hG
  have hsGL : √G ≤ √L := sqrt_le_sqrt hGL
  have hsL : 0 < √L := by linarith
  have eG : √G*√G = G := mul_self_sqrt hG0.le
  have eL : √L*√L = L := mul_self_sqrt hL0.le
  have hsGL' : √G ≤ L := by nlinarith
  have g4 : L ≤ G*u/2 := by
    have := (div_le_iff₀ (mul_pos hG0 hu)).mp (f4.trans hε1)
    linarith
  have hGG : G*√G ≤ L*L := mul_le_mul hGL hsGL' (by positivity) hL0.le
  refine ⟨?_,?_,?_⟩
  · refine le_of_sq_le_sq ?_ hu.le
    rw [mul_pow,sq_sqrt (by positivity)]
    rcases max_choice 1 R with h | h
    · rw [h]
      have h1 : 2 ≤ u := by
        have : L*2 ≤ L*u := by nlinarith
        exact le_of_mul_le_mul_left this hL0
      nlinarith
    · rw [h]
      refine le_of_mul_le_mul_right ?_ (show 0 < L^2 by positivity)
      have h1 : ε*(G*√G)*u^2 ≤ 1/4*(L*L)*u^2 := by gcongr
      calc 2^2*R*L^2 = 4*(R*L^2) := by ring
        _ ≤ 4*(1/4*(L*L)*u^2) := by linarith
        _ = _ := by ring
  · rw [div_le_div_iff₀ (by positivity) hsL]
    refine le_of_mul_le_mul_right ?_ (show 0 < L*√L by positivity)
    have h1 : ε*(G*√G)*u^2 ≤ 1*(L*√G)*u^2 := by gcongr; linarith
    calc R*√L*(L*√L) = R*L*(√L*√L) := by ring
      _ = R*L^2 := by rw [eL]; ring
      _ ≤ 1*(L*√G)*u^2 := key.trans h1
      _ ≤ 1*(L*√G)*u^2*√L := le_mul_of_one_le_right (by positivity) (hsG.trans hsGL)
      _ = _ := by ring
  · rw [div_le_div_iff₀ hu hsL,one_mul]
    refine le_of_mul_le_mul_right ?_ hsL
    rw [eL]
    calc L ≤ G*u := by nlinarith [mul_pos hG0 hu]
      _ = √G*u*√G := by nth_rewrite 1 [← eG]; ring
      _ ≤ _ := by gcongr

/-- Upper order from matches, for a large field. -/
theorem match_order_large (hT : 2 ≤ T) (hd : 0 < d) (hs4 : 4 ≤ √(m:ℝ)) (hL : 4096 ≤ log (m:ℝ))
    (hs9 : 80*(⌈2*(4*log (log m))⌉₊:ℝ)^9/√(log m) ≤ 1)
    (hLs : (log (m:ℝ))^2/√m < (1/262144)/16) :
    earlyDraw m T d ≤ (2*tailTotal+400)*√((m:ℝ)*matchFront m T d) := by
  have hs0 : 0 < √(m:ℝ) := by linarith
  have hm0 : (0:ℝ) < m := sqrt_pos.mp hs0
  have hmn : 0 < m := Nat.cast_pos.mp hm0
  have hm16 : (16:ℝ) ≤ m := by nlinarith [mul_self_sqrt hm0.le]
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hG := one_le_matchFront m T d
  have htt := tailTotal_nonneg
  set G := matchFront m T d with hGdef
  set L := log (m:ℝ)
  set s := √(m:ℝ)
  have hL0 : 0 < L := by linarith
  have hW := sqrt_nonneg ((m:ℝ)*G)
  have hsW : s ≤ √((m:ℝ)*G) := sqrt_le_sqrt (le_mul_of_one_le_right hm0.le hG)
  have scale : √((m:ℝ)*(4096*G)) = 64*√((m:ℝ)*G) := by
    rw [show (m:ℝ)*(4096*G) = 64^2*(m*G) by ring,sqrt_mul (by positivity),sqrt_sq (by norm_num)]
  rcases lt_or_ge L (4096*G) with hbig | hsmall
  · refine (single_read (by exact_mod_cast (by linarith : (8:ℝ) ≤ m)) (by omega) hd).trans ?_
    have h1 : √((m:ℝ)*L) ≤ 64*√((m:ℝ)*G) := by
      rw [← scale]; exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbig.le hm0.le)
    nlinarith
  have g1 : log⁺ (s/T) ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have g2 : matchCost m T d ≤ G :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have g3 : L/d ≤ G := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set y := s/T*(L/d)^2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hyG : y ≤ G*√G := by
    have h1 : y^((2:ℝ)/3) ≤ G := by
      rcases min_choice L (y^((2:ℝ)/3)) with h | h
      · have : matchCost m T d = L := h
        linarith
      · have : matchCost m T d = y^((2:ℝ)/3) := h
        linarith
    calc y = (y^((2:ℝ)/3))^((3:ℝ)/2) := by rw [← rpow_mul hy0]; norm_num
      _ ≤ G^((3:ℝ)/2) := rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = G*√G := by
          rw [sqrt_eq_rpow,show (3:ℝ)/2 = 1+1/2 by norm_num,rpow_add (by linarith),rpow_one]
  have hG' : 1 ≤ 4096*G := by linarith
  have hroot : √(4096*G) = 64*√G := by
    rw [show (4096:ℝ)*G = 64^2*G by ring,sqrt_mul (by positivity),sqrt_sq (by norm_num)]
  have hbase : s/T*(L/d)^2 ≤ 1/262144*(4096*G*√(4096*G)) := by
    rw [hroot]
    calc _ = y := rfl
      _ ≤ G*√G := hyG
      _ = _ := by ring
  set u := min d ⌊s/2⌋₊
  have hu0 : 0 < u := lt_min hd (Nat.floor_pos.mpr (by linarith))
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr hu0
  have hu1 : 2*(u:ℝ) ≤ s := by
    have := (Nat.cast_le (α:=ℝ).mpr (min_le_right d ⌊s/2⌋₊)).trans (Nat.floor_le (by linarith))
    linarith
  have hch : (u:ℝ) = d ∨ u = ⌊s/2⌋₊ := (min_choice d ⌊s/2⌋₊).imp (fun h => congrArg Nat.cast h) id
  have key := capped (u:=u) hs4 hT1 hd0 hG' (by norm_num) hbase hLs hch
  have hsq : √(1/262144:ℝ) = 1/512 := by
    rw [show (1/262144:ℝ) = (1/512)^2 by norm_num,sqrt_sq (by norm_num)]
  have f4 : L/(4096*G*u) ≤ √(1/262144:ℝ) := by
    rw [hsq,div_le_div_iff₀ (by positivity) (by norm_num)]
    rcases hch with h | h
    · rw [h]
      have : L ≤ G*d := (div_le_iff₀ hd0).mp g3
      linarith
    · have h1 : s/4 ≤ u := by
        rw [h]
        have := Nat.lt_floor_add_one (s/2)
        linarith
      have h2 : L ≤ s := by
        rw [div_lt_iff₀ hs0] at hLs
        nlinarith
      have h3 : (u:ℝ) ≤ G*u := le_mul_of_one_le_left hu'.le hG
      linarith
  have hle : √(1/262144:ℝ) ≤ 1/2 := by rw [hsq]; norm_num
  obtain ⟨f1,f2,f3⟩ := order_facts (show 0 ≤ s/T by positivity) hG' hsmall hu' (by norm_num) hle key f4
  have main := match_core (ε:=1/262144) (δ:=1) (x:=max 1 (s/T)) hT one_pos le_rfl
    (by rw [hsq]; norm_num) hs4 (le_max_left _ _) (le_max_right _ _) hG' hsmall
    (by linarith) hs9 hu0 (min_le_left _ _) hu1 key f1 f2 f3 f4
  have hhead := head_order (m:=m) (T:=T) hmn (le_max_left 1 (s/T))
    (by rw [← posLog_eq_log_max_one (by positivity)]; linarith [posLog_nonneg (x:=s/T)])
  have hord : order m T ≤ 2*√((m:ℝ)*G) := by
    unfold order
    rw [two_root]
    refine sqrt_le_sqrt ?_
    have : 1+log⁺ (s/T) ≤ 4*G := by linarith
    calc (m:ℝ)*(1+log⁺ (s/T)) ≤ m*(4*G) := mul_le_mul_of_nonneg_left this hm0.le
      _ = _ := by ring
  rw [one_mul,scale] at main
  have h9 : (2*tailTotal+1)*s ≤ (2*tailTotal+1)*√((m:ℝ)*G) :=
    mul_le_mul_of_nonneg_left hsW (by linarith)
  linarith

/-- Lower order from matches, for a large field. -/
theorem match_lower_large (hT : 0 < T) (hd : 0 < d) (hL : 1000 ≤ log (m:ℝ))
    (hfar : (log (m:ℝ))^20 ≤ √(m:ℝ)) (hB : 1 ≤ matchCost m T d)
    (hTB : (T:ℝ) ≤ √((m:ℝ)*matchCost m T d)) :
    √((m:ℝ)*matchCost m T d) ≤ 100000*drawCost m T d := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hT0 : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hB0 : 0 ≤ matchCost m T d := by linarith
  have hsB := sq_sqrt hB0
  rw [sqrt_mul hm0] at hTB ⊢
  refine scale_lower (ℓ:=log m) (β:=√(matchCost m T d))
    ⟨sq_sqrt hm0,rfl,hL,hfar,one_le_sqrt.mpr hB,?_,hT,hd,?_,hTB⟩
  · rw [hsB]; exact matchCost_le _ _ _
  · set y := √(m:ℝ)/T*(log m/d)^2 with hy
    have hy0 : 0 ≤ y := by positivity
    have h1 : √(matchCost m T d)^3 ≤ y := by
      have h2 : matchCost m T d ≤ y^((2:ℝ)/3) := min_le_right _ _
      calc √(matchCost m T d)^3 ≤ √(y^((2:ℝ)/3))^3 :=
            pow_le_pow_left₀ (sqrt_nonneg _) (sqrt_le_sqrt h2) 3
        _ = y := by
            rw [sqrt_eq_rpow,← rpow_natCast,← rpow_mul hy0,← rpow_mul hy0]; norm_num
    calc (T:ℝ)*(d:ℝ)^2*√(matchCost m T d)^3 ≤ T*(d:ℝ)^2*y := by gcongr
      _ = _ := by rw [hy]; field_simp

#print axioms JointRanks.Reading.match_order_large
#print axioms JointRanks.Reading.match_lower_large
end JointRanks.Reading
