import ShortUpper
import FrontOrder

/-! Theorem 6, first upper bound, for every d, and the upper order of Theorem 4. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real JointRanks.Reading JointRanks.Rare Filter

theorem less_room {m T d d' : ℕ} (hm : 0 < m) (h : d' ≤ d) : earlyDraw m T d ≤ earlyDraw m T d' :=
  early_mono hm perDraw_none fun _ hS j => (hS j).trans h

theorem leading_low {m d : ℕ} {x : ℝ} : 2*√((m:ℝ)*V 0) ≤ leading m d x := by
  unfold leading
  have : (0:ℝ) ≤ log m/(8*(reach d x)^2) := by
    have := log_natCast_nonneg m; positivity
  have h := value_mono this
  gcongr

/-- The degree argument of V. -/
theorem argument_upper {L d A : ℝ} (hL : 0 ≤ L) (hd : 0 < d) (hA : 0 < A) :
    L/(8*reach d A^2) ≤ max (L/d/(8*d)) (L/d/(4*A)) := by
  have h1 := reach_low hd hA.le
  have h2 : 0 < min (d^2) (d*A/2) := lt_min (by positivity) (by positivity)
  have h3 : L/(8*reach d A^2) ≤ L/(8*min (d^2) (d*A/2)) := by gcongr
  refine h3.trans ?_
  rcases min_choice (d^2) (d*A/2) with h | h <;> rw [h]
  · refine (le_of_eq ?_).trans (le_max_left _ _); field_simp
  · refine (le_of_eq ?_).trans (le_max_right _ _); field_simp; ring

theorem base_floor {m d : ℕ} (hm : 0 < m) (hL : 2 ≤ log (m:ℝ)) :
    base m ⌊log (m:ℝ)⌋₊ ≤ √2*base m d := by
  have h1 := floor_half (show 1 ≤ log (m:ℝ) by linarith)
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h2 : √2*√(m:ℝ) ≤ √2*base m d := mul_le_mul_of_nonneg_left (le_max_right _ _) (sqrt_nonneg _)
  refine le_trans (max_le ?_ ?_) h2
  · unfold turning
    rw [← sqrt_mul (by norm_num),mul_comm (2:ℝ)]
    refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hm0.le)
    rw [div_le_iff₀ (by linarith)]; linarith
  · exact le_mul_of_one_le_left (sqrt_nonneg _) (one_le_sqrt.mpr (by norm_num))

/-- Theorem 6, first upper bound: S ≤ (1+ε) D(A) once A and m are large. -/
theorem short_upper {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ A₀ : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ T d : ℕ, 0 < d → 0 < T → A₀ ≤ excess m T d →
      earlyDraw m T d ≤ (1+ε)*leading m d (excess m T d) := by
  obtain ⟨A₁,hA1⟩ := short_core (ε:=ε/21) (by positivity) (by linarith)
  refine ⟨max (A₁+1) (6/ε+1),?_⟩
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hA1,hL.eventually_ge_atTop 2,hL.eventually_ge_atTop (6/ε),eventually_gt_atTop 0]
    with m hA1 hL2 hLε hm T d hd hT hA
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hld : 0 ≤ leading m d (excess m T d) := le_trans (by positivity) leading_low
  rcases le_or_gt (d:ℝ) (log m) with h | h
  · refine (hA1 T d hd h hT (by linarith [le_max_left (A₁+1) (6/ε+1)])).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hld
  have hL0 : 0 < log (m:ℝ) := by linarith
  have hf1 := floor_half (show 1 ≤ log (m:ℝ) by linarith)
  have hf2 : (⌊log (m:ℝ)⌋₊:ℝ) ≤ log m := Nat.floor_le hL0.le
  have hf0 : 0 < ⌊log (m:ℝ)⌋₊ := Nat.floor_pos.mpr (by linarith)
  have hfd : ⌊log (m:ℝ)⌋₊ ≤ d := by
    have : (⌊log (m:ℝ)⌋₊:ℝ) ≤ d := hf2.trans h.le
    exact_mod_cast this
  have hb1 := base_pos (d:=⌊log (m:ℝ)⌋₊) hm
  have hb2 := base_pos (d:=d) hm
  have hT' : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hA' : excess m T d-1 ≤ excess m T ⌊log (m:ℝ)⌋₊ := by
    unfold excess
    rw [sub_le_iff_le_add,← log_exp 1,← log_mul (by positivity) (exp_pos 1).ne']
    refine log_le_log (by positivity) ?_
    rw [div_mul_eq_mul_div,div_le_div_iff₀ hb2 hb1,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hT'.le
    have h1 : √2 ≤ exp 1 := by
      have h2 := add_one_le_exp (1:ℝ)
      have h3 : √2 ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
      linarith
    exact (base_floor hm hL2).trans (mul_le_mul_of_nonneg_right h1 hb2.le)
  refine (less_room hm hfd).trans ((hA1 T _ hf0 hf2 hT (by
    linarith [le_max_left (A₁+1) (6/ε+1)])).trans ?_)
  have hA6 : 6/ε ≤ excess m T ⌊log (m:ℝ)⌋₊ := by linarith [le_max_right (A₁+1) (6/ε+1)]
  have hf0' : (0:ℝ) < ⌊log (m:ℝ)⌋₊ := Nat.cast_pos.mpr hf0
  generalize excess m T ⌊log (m:ℝ)⌋₊ = A' at *
  generalize (⌊log (m:ℝ)⌋₊) = d' at *
  have hA0 : 0 < A' := lt_of_lt_of_le (by positivity) hA6
  have harg : log m/(8*(reach d' A')^2) ≤ ε/12 := by
    refine (argument_upper hL0.le hf0' hA0).trans ?_
    have h1 : log (m:ℝ)/d' ≤ 2 := by rw [div_le_iff₀ hf0']; linarith
    rw [div_le_iff₀ hε] at hA6 hLε
    refine max_le ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      have : 6 ≤ 2*(d':ℝ)*ε := by nlinarith
      linarith
    · rw [div_le_iff₀ (by positivity)]
      linarith
  have hV : V (log m/(8*(reach d' A')^2)) ≤ V 0+ε/12 := by
    have h1 := le_abs_self (V (ε/12)-V 0)
    have h2 := value_change (ε/12) 0
    rw [sub_zero,abs_of_pos (show 0 < ε/12 by positivity)] at h2
    linarith [value_mono harg]
  have hV' : V (log m/(8*(reach d' A')^2)) ≤ (1+ε/3)*V 0 := by
    have := value_low; nlinarith
  have h1 : leading m d' A' ≤ (1+ε/3)*(2*√((m:ℝ)*V 0)) := by
    have := root_scale hm0.le (show 1 ≤ 1+ε/3 by linarith) (by linarith [value_low]) hV'
    unfold leading; linarith
  have h2 : (0:ℝ) ≤ 2*√((m:ℝ)*V 0) := by positivity
  calc _ ≤ (1+7*(ε/21))*((1+ε/3)*(2*√((m:ℝ)*V 0))) := by gcongr
    _ = (1+ε/3)^2*(2*√((m:ℝ)*V 0)) := by ring
    _ ≤ (1+ε)*(2*√((m:ℝ)*V 0)) := mul_le_mul_of_nonneg_right (by nlinarith) h2
    _ ≤ _ := mul_le_mul_of_nonneg_left leading_low (by linarith)

/-- Outside the early range only two terms of the front are left. -/
theorem late_front {m T d : ℕ} (hm : 0 < m) (hd : 0 < d) (h : ¬Early m T d) :
    base m d = turning m d ∧ 0 < excess m T d ∧
      log m/d/(1+excess m T d) ≤ front m T d ∧ log m/d/d ≤ front m T d ∧
      matchFront m T d ≤ (1+excess m T d)*front m T d := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  unfold Early at h
  push Not at h
  obtain ⟨h1,h2⟩ := h
  have hq : 1 ≤ log m/d := (one_le_div hd0).mpr h2.le
  have hb : base m d = turning m d :=
    max_eq_left (sqrt_le_sqrt (le_mul_of_one_le_right hm0.le hq))
  have ht : 0 < turning m d := by rw [← hb]; exact base_pos hm
  have hx : 1 < T/turning m d := (one_lt_div ht).mpr h1
  have hA : 0 < excess m T d := by unfold excess; rw [hb]; exact log_pos hx
  have hp : log⁺ (T/turning m d) = excess m T d := by
    unfold excess
    rw [hb]
    exact posLog_eq_log (by rw [abs_of_pos (by linarith)]; exact hx.le)
  have f1 : log m/d/(1+excess m T d) ≤ front m T d := by
    unfold front; rw [hp]
    exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have f0 := one_le_front m T d
  refine ⟨hb,hA,f1,?_,?_⟩
  · unfold front
    exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · have hm1 : front m T d ≤ (1+excess m T d)*front m T d :=
      le_mul_of_one_le_left (by linarith) (by linarith)
    unfold matchFront
    refine max_le (f0.trans hm1) (max_le ?_ (max_le ?_ ?_))
    · refine le_trans ?_ hm1
      unfold front; exact (le_max_left _ _).trans (le_max_right _ _)
    · refine le_trans ?_ hm1
      unfold front; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [div_le_iff₀ (by linarith)] at f1
      linarith

/-- Theorem 4, upper order for all parameters. -/
theorem front_upper : ∃ C : ℝ, 0 < C ∧ ∀ m T d : ℕ, 0 < m → 2 ≤ T → 0 < d →
    earlyDraw m T d ≤ C*√((m:ℝ)*front m T d) := by
  obtain ⟨_,C₁,_,hE⟩ := early_order
  obtain ⟨C₂,hC2,hM⟩ := match_order
  obtain ⟨A₀,hA⟩ := short_upper one_pos le_rfl
  obtain ⟨m₁,hm₁⟩ := eventually_atTop.mp hA
  refine ⟨|C₁|+C₂*(2+|A₀|)+4+√m₁,by positivity,fun m T d hm hT hd => ?_⟩
  have hF := one_le_front m T d
  have hs := sqrt_nonneg ((m:ℝ)*front m T d)
  have a1 := abs_nonneg C₁
  have a2 : 0 ≤ C₂*(2+|A₀|) := by positivity
  have a3 := sqrt_nonneg (m₁:ℝ)
  by_cases he : Early m T d
  · refine (hE m T d hm hT hd he).2.trans (mul_le_mul_of_nonneg_right ?_ hs)
    linarith [le_abs_self C₁]
  obtain ⟨b1,b2,b3,b4,b5⟩ := late_front hm hd he
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rcases lt_or_ge m m₁ with h | h
  · have h1 : earlyDraw m T d ≤ m := early_field hm perDraw_none
    have h2 : √(m:ℝ) ≤ √((m:ℝ)*front m T d) := sqrt_le_sqrt (le_mul_of_one_le_right hm0.le hF)
    calc _ ≤ (m:ℝ) := h1
      _ = √(m:ℝ)*√m := (mul_self_sqrt hm0.le).symm
      _ ≤ √(m₁:ℝ)*√((m:ℝ)*front m T d) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hs
  rcases le_or_gt (max |A₀| 1) (excess m T d) with h2 | h2
  · refine (hm₁ m h T d hd (by omega) ((le_abs_self _).trans ((le_max_left _ _).trans h2))).trans ?_
    have h3 : 1 ≤ excess m T d := (le_max_right _ _).trans h2
    have h4 : V (log m/(8*(reach d (excess m T d))^2)) ≤ front m T d := by
      refine value_upper.trans (max_le hF ((argument_upper (log_natCast_nonneg m) hd0 b2).trans
        (max_le ?_ ?_)))
      · refine le_trans ?_ b4
        have := log_natCast_nonneg m
        gcongr
        linarith
      · refine le_trans ?_ b3
        have := log_natCast_nonneg m
        gcongr
        linarith
    calc _ = 4*√((m:ℝ)*V (log m/(8*(reach d (excess m T d))^2))) := by unfold leading; ring
      _ ≤ 4*√((m:ℝ)*front m T d) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hs
  · refine (hM m T d hm hT hd).trans ?_
    have h3 : matchFront m T d ≤ (2+|A₀|)*front m T d := by
      refine b5.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      rcases max_choice |A₀| 1 with e | e <;> rw [e] at h2
      · linarith
      · linarith [abs_nonneg A₀]
    have h4 := root_scale hm0.le (show 1 ≤ 2+|A₀| by linarith [abs_nonneg A₀]) (by linarith) h3
    calc _ ≤ C₂*((2+|A₀|)*√((m:ℝ)*front m T d)) := mul_le_mul_of_nonneg_left h4 hC2.le
      _ = C₂*(2+|A₀|)*√((m:ℝ)*front m T d) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hs

#print axioms JointRanks.Degree.short_upper
#print axioms JointRanks.Degree.front_upper
end JointRanks.Degree
