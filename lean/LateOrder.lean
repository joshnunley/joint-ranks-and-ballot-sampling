import ShortLower
import MoreDraws

/-! Theorem 4: the uniform order for all parameters. -/
noncomputable section
namespace JointRanks.Degree
open Finset Filter Real JointRanks.Reading
variable {m T T' d : ℕ}

theorem drawCost_antitone (hm : 0 < m) (h : T ≤ T') : drawCost m T' d ≤ drawCost m T d :=
  distortion_widen hm h (by simp [perDraw]) fun S hS j => by
    unfold extend
    split
    · exact hS _
    · simp

/-- The part of the front that is left when the number of draws is large. -/
def lateFront (m d : ℕ) (a : ℝ) : ℝ := max 1 (max (log m/d/d) (log m/d/(1+a)))

theorem one_le_late (m d : ℕ) (a : ℝ) : 1 ≤ lateFront m d a := le_max_left _ _

theorem late_facts' (hm : 0 < m) (hd : 0 < d) (h : ¬Early m T d) :
    0 < T ∧ (d:ℝ) < log m ∧ 0 < excess m T d ∧ (T:ℝ) = turning m d*exp (excess m T d) ∧
      1 ≤ turning m d ∧ √(m:ℝ) ≤ T := by
  obtain ⟨hb,hA,_⟩ := late_front hm hd h
  unfold Early at h
  push Not at h
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs : √(m:ℝ) ≤ turning m d :=
    sqrt_le_sqrt (le_mul_of_one_le_right (by linarith) ((one_le_div hd0).mpr h.2.le))
  have h1 : 1 ≤ turning m d := (one_le_sqrt.mpr hm1).trans hs
  have hT : 0 < T := Nat.cast_pos.mp ((by linarith : (0:ℝ) < turning m d).trans h.1)
  refine ⟨hT,h.2,hA,?_,h1,hs.trans h.1.le⟩
  have := excess_draws (T:=T) (d:=d) hm hT
  rwa [hb] at this

theorem front_late (hm : 0 < m) (hd : 0 < d) (h : ¬Early m T d) :
    front m T d ≤ 2*lateFront m d (excess m T d) := by
  obtain ⟨hT,hdl,hA,hTe,h1,hsT⟩ := late_facts' hm hd h
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hT0 : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hl0 : 0 < log (m:ℝ) := hd0.trans hdl
  set A := excess m T d with hAd
  have hq0 : 0 < log (m:ℝ)/d := by positivity
  have hW := one_le_late m d A
  have b1 : log m/d/d ≤ lateFront m d A := (le_max_left _ _).trans (le_max_right _ _)
  have b2 : log m/d/(1+A) ≤ lateFront m d A := (le_max_right _ _).trans (le_max_right _ _)
  have hr : log⁺ (T/turning m d) = A := by
    have h2 : T/turning m d = exp A := by rw [hTe]; field_simp
    rw [h2,posLog_eq_log (by rw [abs_of_pos (exp_pos _)]; exact one_le_exp hA.le),log_exp]
  unfold front
  rw [hr]
  refine max_le (by linarith) (max_le ?_ (max_le ?_ (max_le (by linarith) (by linarith))))
  · have h2 : log⁺ (√(m:ℝ)/T) = 0 :=
      posLog_eq_zero_iff _ |>.mpr (by
        rw [abs_of_nonneg (by positivity)]; exact (div_le_one hT0).mpr hsT)
    rw [h2]; linarith
  · refine (min_le_right _ _).trans ?_
    set q := log (m:ℝ)/d with hq
    have h3 : √(m:ℝ)/T*q^2 = q^((3:ℝ)/2)*exp (-A) := by
      have h4 : turning m d = √(m:ℝ)*√q := sqrt_mul hm0.le _
      have h5 : q^2 = q^((3:ℝ)/2)*√q := by
        rw [sqrt_eq_rpow,← rpow_add hq0,← rpow_natCast]; norm_num
      have h6 : 0 < √(m:ℝ) := sqrt_pos.mpr hm0
      have h7 : 0 < √q := sqrt_pos.mpr hq0
      rw [hTe,h4,h5,exp_neg]
      field_simp
    have h4 : (√(m:ℝ)/T*q^2)^((2:ℝ)/3) = q*exp (-(2*A/3)) := by
      rw [h3,mul_rpow (by positivity) (exp_pos _).le,← rpow_mul hq0.le,← exp_mul]
      congr 2
      · norm_num
      · ring
    rw [h4]
    have h5 : q*exp (-(2*A/3)) ≤ 2*(q/(1+A)) := by
      rw [exp_neg,← div_eq_mul_inv,← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (by linarith)]
      have h6 := add_one_le_exp (2*A/3)
      calc q*(1+A) ≤ q*(2*exp (2*A/3)) := by gcongr; linarith
        _ = _ := by ring
    linarith

/-- The value of V at twice the excess. -/
theorem late_value (hd : 0 < d) {A : ℝ} (hA : 0 < A) :
    lateFront m d A ≤ 16*V (log m/(8*reach d (2*A)^2)) := by
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hl0 : 0 ≤ log (m:ℝ) := log_natCast_nonneg m
  have hr := reach_pos hd0 (show 0 < 2*A by linarith)
  have h1 : reach d (2*A)^2 ≤ d*(2*A) := reach_square hd0 (by linarith)
  have h2 : reach d (2*A)^2 ≤ (d:ℝ)^2 :=
    pow_le_pow_left₀ hr.le (reach_le hd0.le (by linarith)) 2
  have h3 := value_lower (L:=log m/(8*reach d (2*A)^2)) (by positivity)
  have h4 := value_ge (log m/(8*reach d (2*A)^2))
  refine max_le (by linarith) (max_le ?_ ?_)
  · have h5 : log m/(8*(d:ℝ)^2) ≤ log m/(8*reach d (2*A)^2) := by gcongr
    have h6 : log m/d/d = 8*(log m/(8*(d:ℝ)^2)) := by field_simp
    rw [h6]; linarith
  · have h5 : log m/(8*(d*(2*A))) ≤ log m/(8*reach d (2*A)^2) := by gcongr
    have h6 : log m/d/A = 16*(log m/(8*(d*(2*A)))) := by field_simp; ring
    have h7 : log m/d/(1+A) ≤ log m/d/A := by gcongr; linarith
    linarith

theorem late_change (hd : 0 < d) {a b K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 1 ≤ K)
    (h : 1+b ≤ K*(1+a)) : lateFront m d a ≤ K*lateFront m d b := by
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hl0 : 0 ≤ log (m:ℝ) := log_natCast_nonneg m
  have h0 := one_le_late m d b
  have h1 : lateFront m d b ≤ K*lateFront m d b := le_mul_of_one_le_left (by linarith) hK
  refine max_le (h0.trans h1) (max_le ?_ ?_)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans h1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
      (by linarith : 0 ≤ K))
    rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    calc _ ≤ log m/d*(K*(1+a)) := by gcongr
      _ = _ := by ring

/-- Lower order in the late range. -/
theorem late_lower : ∃ c : ℝ, 0 < c ∧ ∀ m T d : ℕ, 0 < m → 0 < d → ¬Early m T d →
    c*√((m:ℝ)*front m T d) ≤ drawCost m T d := by
  obtain ⟨A₀,hA⟩ := short_lower (ε:=1/2) (by norm_num) (by norm_num)
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp hA
  set K := 2+|A₀| with hK
  have hK2 : 2 ≤ K := by linarith [abs_nonneg A₀]
  refine ⟨1/(32*K+2*m₁),by positivity,fun m T d hm hd he => ?_⟩
  obtain ⟨hT,hdl,hA0,hTe,hb1,hsT⟩ := late_facts' hm hd he
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl0 : 0 < log (m:ℝ) := by linarith
  have hF := front_late hm hd he
  have hS : 1 ≤ drawCost m T d := distortion_one hm perDraw_none
  rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
  have hm₁0 : (0:ℝ) ≤ m₁ := Nat.cast_nonneg _
  rcases lt_or_ge m m₁ with h | h
  · have h2 : lateFront m d (excess m T d) ≤ 1+log m := by
      refine max_le (by linarith) (max_le ?_ ?_)
      · have : log m/d/d ≤ log m := (div_le_self (by positivity) hd1).trans (div_le_self hl0.le hd1)
        linarith
      · have : log m/d/(1+excess m T d) ≤ log m :=
          (div_le_self (by positivity) (by linarith)).trans (div_le_self hl0.le hd1)
        linarith
    have h3 : √((m:ℝ)*front m T d) ≤ 2*m := by
      refine sqrt_le_iff.mpr ⟨by linarith,?_⟩
      have h4 := log_le_sub_one_of_pos (show (0:ℝ) < m by linarith)
      have h5 : front m T d ≤ 2*m := by linarith
      nlinarith
    have h4 : (m:ℝ) ≤ m₁ := by exact_mod_cast h.le
    nlinarith
  -- the number of draws is increased when the excess is bounded
  obtain ⟨T',hT',hTT,hAe,hAb⟩ : ∃ T' : ℕ, 0 < T' ∧ T ≤ T' ∧ A₀ ≤ excess m T' d ∧
      0 < excess m T' d ∧ 1+excess m T' d ≤ K*(1+excess m T d) := by
    rcases le_total |A₀| (excess m T d) with h2 | h2
    · refine ⟨T,hT,le_rfl,(le_abs_self _).trans h2,hA0,?_⟩
      exact le_mul_of_one_le_left (by linarith) (by linarith)
    · obtain ⟨hb,_⟩ := late_front hm hd he
      have ht0 : 0 < turning m d := by linarith
      have hx : T ≤ ⌈turning m d*exp |A₀|⌉₊ := by
        have : (T:ℝ) ≤ turning m d*exp |A₀| := by rw [hTe]; gcongr
        exact_mod_cast this.trans (Nat.le_ceil _)
      have hx0 : 0 < ⌈turning m d*exp |A₀|⌉₊ := hT.trans_le hx
      have h3 : |A₀| ≤ excess m ⌈turning m d*exp |A₀|⌉₊ d := by
        unfold excess
        rw [hb,le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr hx0) ht0),le_div_iff₀ ht0,mul_comm]
        exact Nat.le_ceil _
      have h4 : excess m ⌈turning m d*exp |A₀|⌉₊ d ≤ 1+|A₀| := by
        unfold excess
        rw [hb,log_le_iff_le_exp (div_pos (Nat.cast_pos.mpr hx0) ht0),div_le_iff₀ ht0,exp_add]
        have h5 := (Nat.ceil_lt_add_one (show 0 ≤ turning m d*exp |A₀| by positivity)).le
        have h6 : 2 ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
        have h7 : 1 ≤ turning m d*exp |A₀| := one_le_mul_of_one_le_of_one_le hb1
          (one_le_exp (abs_nonneg _))
        calc _ ≤ turning m d*exp |A₀|+1 := h5
          _ ≤ 2*(turning m d*exp |A₀|) := by linarith
          _ ≤ exp 1*(turning m d*exp |A₀|) := by gcongr
          _ = _ := by ring
      refine ⟨_,hx0,hx,(le_abs_self _).trans h3,hA0.trans_le (h2.trans h3),?_⟩
      calc _ ≤ K*1 := by linarith
        _ ≤ _ := by gcongr; linarith
  have h1 := (hm₁ m h T' d hd hT' hAe).trans (drawCost_antitone hm hTT)
  have h2 := late_value (m:=m) hd hAb.1
  have h3 := late_change (m:=m) hd hA0.le hAb.1.le (by linarith : 1 ≤ K) hAb.2
  have h4 : front m T d ≤ 32*K*V (log m/(8*reach d (2*excess m T' d)^2)) := by nlinarith
  have h5 := root_scale (m:=m) (c:=32*K) (by linarith) (by linarith)
    (by have := value_lower (L:=log m/(8*reach d (2*excess m T' d)^2)) (by positivity); linarith) h4
  unfold leading at h1
  have h6 : √((m:ℝ)*V (log m/(8*reach d (2*excess m T' d)^2))) ≤ drawCost m T d := by linarith
  calc _ ≤ 32*K*√((m:ℝ)*V (log m/(8*reach d (2*excess m T' d)^2))) := h5
    _ ≤ 32*K*drawCost m T d := by gcongr
    _ ≤ _ := by nlinarith

/-- Theorem 4, uniform order for all parameters. The upper bound holds with all positions chosen
in advance. -/
theorem front_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m T d : ℕ, 0 < m → 2 ≤ T → 0 < d →
    c*√((m:ℝ)*front m T d) ≤ drawCost m T d ∧ earlyDraw m T d ≤ C*√((m:ℝ)*front m T d) := by
  obtain ⟨c₁,_,h1,hE⟩ := early_order
  obtain ⟨c₂,h2,hL⟩ := late_lower
  obtain ⟨C,hC,hU⟩ := front_upper
  refine ⟨min c₁ c₂,C,lt_min h1 h2,hC,fun m T d hm hT hd => ⟨?_,hU m T d hm hT hd⟩⟩
  have hs := sqrt_nonneg ((m:ℝ)*front m T d)
  by_cases he : Early m T d
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans (hE m T d hm hT hd he).1
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs).trans (hL m T d hm hd he)

#print axioms JointRanks.Degree.front_order

end JointRanks.Degree
