import TableLimit

/-! Theorem 7. A number of draws m^(1/2+o(1)), with at most d positions on each and all positions
chosen in advance, attains the value of the complete tables of order d. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real JointRanks.Reading JointRanks.Rare JointRanks.Rankings JointRanks.Hide Filter Topology

/-- The margin (log m)^(3/4). -/
def margin (m : ℕ) : ℝ := √(log m)*√√(log m)
/-- The number of draws. It depends on the field only. -/
def enough (m : ℕ) : ℕ := ⌈√(m:ℝ)*exp (margin m)⌉₊

theorem field_log : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem margin_nonneg (m : ℕ) : 0 ≤ margin m := by unfold margin; positivity

theorem enough_pos {m : ℕ} (hm : 0 < m) : 0 < enough m := by
  have : (0:ℝ) < m := Nat.cast_pos.mpr hm
  exact Nat.ceil_pos.mpr (by positivity)

theorem enough_low {m : ℕ} (hm : 0 < m) : margin m ≤ log (enough m/√(m:ℝ)) := by
  have hR : 0 < √(m:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have h0 : (0:ℝ) < enough m := Nat.cast_pos.mpr (enough_pos hm)
  rw [le_log_iff_exp_le (by positivity),le_div_iff₀ hR,mul_comm]
  exact Nat.le_ceil _

/-- The number of draws is m^(1/2+o(1)). -/
theorem enough_power : Tendsto (fun m : ℕ => log (enough m)/log m) atTop (𝓝 (1/2)) := by
  have h1 : Tendsto (fun m : ℕ => margin m/log m) atTop (𝓝 0) := by
    have h2 : Tendsto (fun m : ℕ => (√√(log (m:ℝ)))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp field_log))
    refine h2.congr' ?_
    filter_upwards [field_log.eventually_gt_atTop 0] with m h
    have h3 : 0 < √(log (m:ℝ)) := sqrt_pos.mpr h
    have h4 : 0 < √√(log (m:ℝ)) := sqrt_pos.mpr h3
    unfold margin
    rw [inv_eq_one_div,div_eq_div_iff h4.ne' h.ne',one_mul,mul_assoc,mul_self_sqrt h3.le,
      mul_self_sqrt h.le]
  have h2 : Tendsto (fun m : ℕ => log 2/log (m:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop field_log
  have h3 : Tendsto (fun m : ℕ => 1/2+(margin m/log m+log 2/log m)) atTop (𝓝 (1/2)) := by
    have := (h1.add h2).const_add (1/2)
    rwa [add_zero,add_zero] at this
  have h4 : Tendsto (fun m : ℕ => 1/2+margin m/log m) atTop (𝓝 (1/2)) := by
    have := h1.const_add (1/2)
    rwa [add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h4 h3 ?_ ?_
  all_goals
    filter_upwards [field_log.eventually_gt_atTop 0,eventually_gt_atTop 0] with m h hm
    have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
    have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hR : 0 < √(m:ℝ) := sqrt_pos.mpr hm0
    have h0 : (0:ℝ) < enough m := Nat.cast_pos.mpr (enough_pos hm)
    have h5 := log_sqrt hm0.le
  · have h6 := enough_low hm
    rw [log_div h0.ne' hR.ne',h5] at h6
    rw [le_div_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne']
    linarith
  · have h6 : (enough m:ℝ) ≤ 2*(√(m:ℝ)*exp (margin m)) := by
      have h7 : 1 ≤ √(m:ℝ)*exp (margin m) :=
        one_le_mul_of_one_le_of_one_le (one_le_sqrt.mpr hm1) (one_le_exp (margin_nonneg m))
      have := (Nat.ceil_lt_add_one (show 0 ≤ √(m:ℝ)*exp (margin m) by linarith)).le
      unfold enough; linarith
    have h7 := log_le_log h0 h6
    rw [log_mul two_ne_zero (by positivity),log_mul hR.ne' (exp_pos _).ne',log_exp,h5] at h7
    rw [div_le_iff₀ h,add_mul,add_mul,div_mul_cancel₀ _ h.ne',div_mul_cancel₀ _ h.ne']
    linarith

/-- The rule with positions chosen in advance attains the value of the tables. -/
theorem limited_upper {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 0 < d →
    earlyDraw m (enough m) d ≤ (1+ε)*tableLead m d := by
  obtain ⟨A₀,hA⟩ := short_upper (ε:=ε/3) (by positivity) (by linarith)
  have hr : Tendsto (fun m : ℕ => √(log (m:ℝ))) atTop atTop := tendsto_sqrt_atTop.comp field_log
  have hg : Tendsto (fun m : ℕ => √(log (m:ℝ))/log (log m)) atTop atTop := by
    have := (root_div_log 1).comp field_log
    simpa only [Function.comp_def,pow_one] using this
  filter_upwards [hA,eventually_gt_atTop 0,field_log.eventually_ge_atTop 3,
    hr.eventually_ge_atTop (2*|A₀|),hr.eventually_ge_atTop (24/ε),hg.eventually_ge_atTop 2]
    with m hA hm h1 h2 h3 h4 d hd
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hl : 0 < log (m:ℝ) := by linarith
  have hll : 0 < log (log (m:ℝ)) := log_pos (by linarith)
  obtain ⟨r1,r2⟩ := excess_range (T:=enough m) hm hd (enough_pos hm) (by linarith)
  have hs1 : 1 ≤ √(log (m:ℝ)) := one_le_sqrt.mpr (by linarith)
  have hq : 1 ≤ √√(log (m:ℝ)) := one_le_sqrt.mpr hs1
  have hss : √(log (m:ℝ))*√(log m) = log m := mul_self_sqrt hl.le
  have hqq : √√(log (m:ℝ))*√√(log m) = √(log m) := mul_self_sqrt (by linarith)
  have hsm : √(log (m:ℝ)) ≤ margin m := le_mul_of_one_le_right (by linarith) hq
  rw [le_div_iff₀ hll] at h4
  have hE : margin m/2 ≤ excess m (enough m) d := by linarith [enough_low hm]
  have hE0 : 0 < margin m/2 := by linarith
  set A := excess m (enough m) d with hAd
  have hA0 : 0 < A := by linarith
  have key := hA (enough m) d hd (enough_pos hm) (by linarith [le_abs_self A₀])
  have ht : 0 ≤ tableLead m d := (tableLead_pos hm).le
  rcases le_or_gt (2*(d:ℝ)) A with h | h
  · have h5 : leading m d A = tableLead m d := by
      unfold leading tableLead; rw [reach_full hd0 h]
    rw [h5] at key
    exact key.trans (mul_le_mul_of_nonneg_right (by linarith) ht)
  have harg : log m/(8*(reach d A)^2) ≤ ε/12 := by
    have hAA : A*A ≥ log m*√(log m)/4 := by
      calc log (m:ℝ)*√(log m)/4 = (margin m/2)*(margin m/2) := by
            unfold margin
            calc _ = (√(log (m:ℝ))*√(log m))*(√√(log (m:ℝ))*√√(log m))/4 := by rw [hss,hqq]
              _ = _ := by ring
        _ ≤ A*A := by gcongr
    have hb : 2/√(log (m:ℝ)) ≤ ε/12 := by
      rw [div_le_iff₀ hε] at h3
      rw [div_le_iff₀ (by linarith)]; linarith
    refine (argument_upper hl.le hd0 hA0).trans (max_le ?_ ?_) <;> refine le_trans ?_ hb
    · rw [div_div,div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    · rw [div_div,div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
  have hv := value_low
  have hV : V (log m/(8*(reach d A)^2)) ≤ (1+ε/3)*V 0 := by
    have h1 := le_abs_self (V (ε/12)-V 0)
    have h2 := value_change (ε/12) 0
    rw [sub_zero,abs_of_pos (show 0 < ε/12 by positivity)] at h2
    nlinarith [value_mono harg]
  have h6 : leading m d A ≤ (1+ε/3)*(2*√((m:ℝ)*V 0)) := by
    have := root_scale hm0.le (show 1 ≤ 1+ε/3 by linarith) (by linarith) hV
    unfold leading; linarith
  have h7 : 2*√((m:ℝ)*V 0) ≤ tableLead m d := by
    unfold tableLead
    have := value_mono (show (0:ℝ) ≤ log m/(8*(d:ℝ)^2) by positivity)
    gcongr
  calc _ ≤ (1+ε/3)*((1+ε/3)*(2*√((m:ℝ)*V 0))) := key.trans (by gcongr)
    _ = (1+ε/3)^2*(2*√((m:ℝ)*V 0)) := by ring
    _ ≤ (1+ε)*tableLead m d := mul_le_mul (by nlinarith) h7 (by positivity) (by linarith)

variable {ι : Type} {l : Filter ι} {m d : ι → ℕ}

/-- Theorem 7: limited reads, chosen in advance, attain the equivalent in Theorem 1. -/
theorem limited_reads (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hdm : ∀ᶠ i in l, d i ≤ m i) :
    Tendsto (fun i => earlyDraw (m i) (enough (m i)) (d i)/tableLead (m i) (d i)) l (𝓝 1) := by
  have hm0 := hm.eventually_gt_atTop 0
  refine ratio_one (hm0.mono fun i h => tableLead_pos h) (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min (1-c) 1 from lt_min (by linarith) one_pos)
    filter_upwards [hm.eventually (table_lower h1 (h2.trans_le (min_le_right _ _))),hd,hm0,hdm]
      with i a1 a2 a3 a4
    refine le_trans ?_ ((a1 (d i) a2).trans ((table_draws a3 a4 _).trans (draw_early a3)))
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (1-c) 1]) (tableLead_pos a3).le
  · obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min (c-1) 1 from lt_min (by linarith) one_pos)
    filter_upwards [hm.eventually (limited_upper h1 (h2.le.trans (min_le_right _ _))),hd,hm0]
      with i a1 a2 a3
    refine (a1 (d i) a2).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (c-1) 1]) (tableLead_pos a3).le

/-- The limited rule and the complete tables have equivalent costs. -/
theorem limited_table (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hdm : ∀ᶠ i in l, d i ≤ m i) :
    Tendsto (fun i => earlyDraw (m i) (enough (m i)) (d i)/tableCost (m i) (d i)) l (𝓝 1) := by
  have h1 := (limited_reads hm hd hdm).div (table_limit hm hd hdm) one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with i h
  exact div_div_div_cancel_right₀ (tableLead_pos h).ne' _ _

#print axioms JointRanks.Degree.enough_power
#print axioms JointRanks.Degree.limited_reads
#print axioms JointRanks.Degree.limited_table
end JointRanks.Degree
