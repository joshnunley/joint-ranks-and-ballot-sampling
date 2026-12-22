import DrawOrder

/-! Theorem 4, uniform order, whenever T ≤ √(m log m / d) or d ≥ log m. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare
variable {m T d : ℕ}

/-- The range in which seeing repeated names decides the order. -/
def Early (m T d : ℕ) : Prop := (T:ℝ) ≤ turning m d ∨ log m ≤ d

theorem early_match (hm : 0 < m) (hT : 0 < T) (hd : 0 < d) (h : Early m T d) :
    log m/d ≤ max 1 (matchCost m T d) ∧
      (1 ≤ matchCost m T d → (T:ℝ) ≤ √((m:ℝ)*matchCost m T d)) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hT0 : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm0
  have hL := log_nat m
  rcases le_or_gt (log (m:ℝ)) d with h1 | h1
  · have hq : log m/d ≤ 1 := (div_le_one hd0).mpr h1
    refine ⟨hq.trans (le_max_left _ _),fun hB => ?_⟩
    have h2 : 1 ≤ (√(m:ℝ)/T*(log m/d)^2)^((2:ℝ)/3) := hB.trans (min_le_right _ _)
    have h3 : 1 ≤ √(m:ℝ)/T*(log m/d)^2 := by
      by_contra e
      exact absurd h2 (not_le.mpr (rpow_lt_one (by positivity) (not_le.mp e) (by norm_num)))
    have h4 : (log (m:ℝ)/d)^2 ≤ 1 := pow_le_one₀ (by positivity) hq
    have h5 : 1 ≤ √(m:ℝ)/T := h3.trans (mul_le_of_le_one_right (by positivity) h4)
    rw [one_le_div hT0] at h5
    exact h5.trans (sqrt_le_sqrt (le_mul_of_one_le_right hm0.le hB))
  · have hT1 : (T:ℝ) ≤ √((m:ℝ)*(log m/d)) := h.resolve_right (not_le.mpr h1)
    set q := log (m:ℝ)/d with hq
    have hq1 : 1 ≤ q := (one_le_div hd0).mpr h1.le
    have hq0 : 0 < q := by linarith
    have hB : q ≤ matchCost m T d := by
      refine le_min (div_le_self hL hd1) ?_
      have h2 : q^((3:ℝ)/2) ≤ √(m:ℝ)/T*q^2 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hT0]
        rw [sqrt_mul hm0.le] at hT1
        calc q^((3:ℝ)/2)*T ≤ q^((3:ℝ)/2)*(√(m:ℝ)*√q) := by gcongr
          _ = √(m:ℝ)*(q^((3:ℝ)/2)*q^((1:ℝ)/2)) := by rw [sqrt_eq_rpow q]; ring
          _ = _ := by rw [← rpow_add hq0,← rpow_natCast]; norm_num
      calc q = (q^((3:ℝ)/2))^((2:ℝ)/3) := by rw [← rpow_mul hq0.le]; norm_num
        _ ≤ _ := rpow_le_rpow (by positivity) h2 (by norm_num)
    exact ⟨hB.trans (le_max_right _ _),fun _ =>
      hT1.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hB hm0.le))⟩

theorem early_front (hm : 0 < m) (hT : 0 < T) (hd : 0 < d) (h : Early m T d) :
    front m T d = matchFront m T d := by
  refine le_antisymm (front_le_match hd) ?_
  have h1 := (early_match hm hT hd h).1
  unfold matchFront front
  refine max_le (le_max_left _ _) (max_le ?_ (max_le ?_ (h1.trans (max_le (le_max_left _ _) ?_))))
  · exact (le_max_left _ _).trans (le_max_right _ _)
  all_goals exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Fields large enough for the estimates. -/
theorem large_fields : ∃ m₀ : ℕ, 16 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → 4 ≤ √(m:ℝ) ∧ 4096 ≤ log (m:ℝ) ∧
    80*(⌈2*(4*log (log m))⌉₊:ℝ)^9/√(log m) ≤ 1 ∧ (log (m:ℝ))^2/√m < (1/262144)/16 ∧
    (log (m:ℝ))^20 ≤ √(m:ℝ) := by
  have hM : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop := tendsto_log_atTop.comp hM
  have hs : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp hM
  have h20 := ((log_pow_root 20).comp hM).eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((hs.eventually (eventually_ge_atTop 4)).and
    ((hL.eventually (eventually_ge_atTop 4096)).and (((iterated_small hL).eventually
      (gt_mem_nhds zero_lt_one)).and (((log_square_small hM).eventually
        (gt_mem_nhds (show (0:ℝ) < (1/262144)/16 by norm_num))).and h20))))
  refine ⟨max 16 n,le_max_left _ _,fun m hm => ?_⟩
  obtain ⟨a1,a2,a3,a4,a5⟩ := hn m ((le_max_right _ _).trans hm)
  refine ⟨a1,a2,a3.le,a4,?_⟩
  simp only [Function.comp] at a5
  exact ((div_lt_one (by linarith)).mp a5).le

/-- Upper order from matches. -/
theorem match_order : ∃ C : ℝ, 0 < C ∧ ∀ m T d : ℕ, 0 < m → 2 ≤ T → 0 < d →
    earlyDraw m T d ≤ C*√((m:ℝ)*matchFront m T d) := by
  obtain ⟨m₀,h0,hm₀⟩ := large_fields
  have ht := tailTotal_nonneg
  refine ⟨2*tailTotal+400+√m₀,by positivity,fun m T d hm hT hd => ?_⟩
  have hW := sqrt_nonneg ((m:ℝ)*matchFront m T d)
  rcases le_or_gt m₀ m with h | h
  · obtain ⟨a1,a2,a3,a4,_⟩ := hm₀ m h
    refine (match_order_large hT hd a1 a2 a3 a4).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [sqrt_nonneg (m₀:ℝ)]) hW
  · have h1 : earlyDraw m T d ≤ m := early_field hm perDraw_none
    have h2 : √(m:ℝ) ≤ √((m:ℝ)*matchFront m T d) :=
      sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg m) (one_le_matchFront m T d))
    calc _ ≤ (m:ℝ) := h1
      _ = √(m:ℝ)*√m := (mul_self_sqrt (Nat.cast_nonneg m)).symm
      _ ≤ √(m₀:ℝ)*√((m:ℝ)*matchFront m T d) := by
          gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hW

/-- Lower order from complete draws and from matches. -/
theorem match_lower : ∃ C : ℝ, 0 < C ∧ ∀ m T d : ℕ, 0 < m → 0 < T → 0 < d →
    (1 ≤ matchCost m T d → (T:ℝ) ≤ √((m:ℝ)*matchCost m T d)) →
    √((m:ℝ)*max 1 (max (log⁺ (√(m:ℝ)/T)) (matchCost m T d))) ≤ C*drawCost m T d := by
  obtain ⟨m₀,h0,hm₀⟩ := large_fields
  obtain ⟨c,_,hc,hs⟩ := sample_order
  refine ⟨1/c+100000+m₀,by positivity,fun m T d hm hT hd hB => ?_⟩
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hS : 1 ≤ drawCost m T d := distortion_one hm perDraw_none
  have h1 : order m T ≤ 1/c*drawCost m T d := by
    rw [one_div_mul_eq_div,le_div_iff₀ hc,mul_comm]
    exact (hs m T hm hT).1.trans (sampleCost_le hm)
  have hc0 : 0 ≤ 1/c*drawCost m T d := by positivity
  have hp := posLog_nonneg (x:=√(m:ℝ)/T)
  have hmono {x : ℝ} (hx : x ≤ 1+log⁺ (√(m:ℝ)/T)) : √((m:ℝ)*x) ≤ order m T :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left hx (by linarith))
  have hm0' : (0:ℝ) ≤ m₀ := Nat.cast_nonneg _
  rcases max_choice 1 (max (log⁺ (√(m:ℝ)/T)) (matchCost m T d)) with h | h
  · rw [h]
    have := hmono (x:=1) (by linarith)
    nlinarith
  rw [h]
  rcases max_choice (log⁺ (√(m:ℝ)/T)) (matchCost m T d) with h | h
  · rw [h]
    have := hmono (x:=log⁺ (√(m:ℝ)/T)) (by linarith)
    nlinarith
  rw [h]
  rcases lt_or_ge (matchCost m T d) 1 with h2 | h2
  · have := hmono (x:=matchCost m T d) (by linarith)
    nlinarith
  rcases le_or_gt m₀ m with h3 | h3
  · obtain ⟨a1,a2,a3,a4,a5⟩ := hm₀ m h3
    have := match_lower_large hT hd (by linarith) a5 h2 (hB h2)
    nlinarith
  · have h4 : √((m:ℝ)*matchCost m T d) ≤ m := by
      refine sqrt_le_iff.mpr ⟨by linarith,?_⟩
      have : matchCost m T d ≤ m := (matchCost_le m T d).trans
        ((log_le_sub_one_of_pos (by linarith)).trans (by linarith))
      nlinarith
    have h5 : (m:ℝ) ≤ m₀ := by exact_mod_cast h3.le
    nlinarith

/-- Theorem 4, uniform order in the early range. The upper bound holds with all positions chosen
in advance. -/
theorem early_order : ∃ c C : ℝ, 0 < c ∧ ∀ m T d : ℕ, 0 < m → 2 ≤ T → 0 < d → Early m T d →
    c*√((m:ℝ)*front m T d) ≤ drawCost m T d ∧ earlyDraw m T d ≤ C*√((m:ℝ)*front m T d) := by
  obtain ⟨C,_,hC⟩ := match_order
  obtain ⟨C',hC',hL⟩ := match_lower
  refine ⟨1/C',C,by positivity,fun m T d hm hT hd he => ?_⟩
  have hT0 : 0 < T := by omega
  rw [early_front hm hT0 hd he]
  refine ⟨?_,hC m T d hm hT hd⟩
  obtain ⟨h1,h2⟩ := early_match hm hT0 hd he
  rw [one_div_mul_eq_div,div_le_iff₀ hC',mul_comm (drawCost m T d)]
  refine le_trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)))
    (hL m T d hm hT0 hd h2)
  unfold matchFront
  refine max_le (le_max_left _ _) (max_le ?_ (max_le ?_ (h1.trans (max_le (le_max_left _ _) ?_))))
  · exact (le_max_left _ _).trans (le_max_right _ _)
  all_goals exact (le_max_right _ _).trans (le_max_right _ _)

#print axioms JointRanks.Reading.early_order
end JointRanks.Reading
