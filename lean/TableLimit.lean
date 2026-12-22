import TableHard
import ShortLimits

/-! Theorem 1 and Corollary 2: the leading constant for exact tables of order d. -/
noncomputable section
namespace JointRanks.Degree
open Finset Filter Topology Real JointRanks.Reading JointRanks.Rare JointRanks.Rankings JointRanks.Hide

/-- For each m there are draws after which the reach is d. -/
theorem many_enough {m d : ℕ} (hm : 0 < m) (A₀ : ℝ) : ∃ T : ℕ, 0 < T ∧ A₀ ≤ excess m T d ∧
    2*(d:ℝ) ≤ excess m T d := by
  have hb : 0 < base m d := base_pos hm
  refine ⟨⌈base m d*exp (max A₀ (2*d))⌉₊,Nat.ceil_pos.mpr (by positivity),?_⟩
  have h : max A₀ (2*d) ≤ excess m ⌈base m d*exp (max A₀ (2*d))⌉₊ d := by
    unfold excess
    rw [le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))) hb),
      le_div_iff₀ hb,mul_comm]
    exact Nat.le_ceil _
  exact ⟨(le_max_left _ _).trans h,(le_max_right _ _).trans h⟩

/-- Theorem 1, upper bound. -/
theorem table_upper {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ m →
    tableCost m d ≤ (1+ε)*tableLead m d := by
  obtain ⟨A₀,hA⟩ := short_upper hε hε1
  filter_upwards [hA,eventually_gt_atTop 0] with m hA hm d hd hdm
  obtain ⟨T,hT,h1,h2⟩ := many_enough (m:=m) (d:=d) hm A₀
  have h3 := hA T d hd hT h1
  have h4 : leading m d (excess m T d) = tableLead m d := by
    unfold leading tableLead
    rw [reach_full (Nat.cast_pos.mpr hd) h2]
  rw [h4] at h3
  exact (table_draws hm hdm T).trans ((draw_early hm).trans h3)

variable {ι : Type} {l : Filter ι} {m d : ι → ℕ}

/-- Theorem 1. -/
theorem table_limit (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i) (hdm : ∀ᶠ i in l, d i ≤ m i) :
    Tendsto (fun i => tableCost (m i) (d i)/tableLead (m i) (d i)) l (𝓝 1) := by
  have hm0 := hm.eventually_gt_atTop 0
  refine ratio_one (hm0.mono fun i h => tableLead_pos h) (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min (1-c) 1 from lt_min (by linarith) one_pos)
    filter_upwards [hm.eventually (table_lower h1 (h2.trans_le (min_le_right _ _))),hd,hm0]
      with i a1 a2 a3
    refine le_trans ?_ (a1 (d i) a2)
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (1-c) 1]) (tableLead_pos a3).le
  · obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min (c-1) 1 from lt_min (by linarith) one_pos)
    filter_upwards [hm.eventually (table_upper h1 (h2.le.trans (min_le_right _ _))),hd,hdm,hm0]
      with i a1 a2 a3 a4
    refine (a1 (d i) a2 a3).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (c-1) 1]) (tableLead_pos a4).le

theorem value_large {L : ℝ} (hL : 1/2 ≤ L) : V L = L := by
  have := finite_value (L:=L) 0 (by norm_num; linarith)
  rw [this]; simp [backward]

/-- Corollary 2, part (i). -/
theorem table_few (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hs : ∀ᶠ i in l, (d i:ℝ) ≤ √(log (m i))/2) (hdm : ∀ᶠ i in l, d i ≤ m i) :
    Tendsto (fun i => tableCost (m i) (d i)/(√((m i:ℝ)*log (m i)/2)/d i)) l (𝓝 1) := by
  refine (table_limit hm hd hdm).congr' ?_
  filter_upwards [hd,hs,hm.eventually_gt_atTop 0] with i h1 h2 h3
  congr 1
  have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr h1
  have hl := log_natCast_nonneg (m i)
  have h4 : (d i:ℝ)^2 ≤ log (m i)/4 := by
    calc _ ≤ (√(log (m i))/2)^2 := by gcongr
      _ = _ := by rw [div_pow,sq_sqrt hl]; norm_num
  unfold tableLead
  rw [value_large (by rw [le_div_iff₀ (by positivity)]; linarith)]
  rw [show (m i:ℝ)*(log (m i)/(8*(d i:ℝ)^2)) = (m i*log (m i)/2)/(2*d i)^2 by field_simp; ring,
    sqrt_div' _ (by positivity),sqrt_sq (by positivity)]
  field_simp

/-- V is continuous on the nonnegative numbers. -/
theorem value_lipschitz {L M : ℝ} (h : L ≤ M) : V M ≤ V L+(M-L) := by
  refine csSup_le ⟨_,contains M 1⟩ ?_
  rintro _ ⟨xs,ha,rfl⟩
  have h1 : score L 1 1 xs ≤ V L := le_csSup (attainable_bounded L) ⟨xs,ha,rfl⟩
  rw [score_change L M]
  have h2 : 0 ≤ xs.sum := List.sum_nonneg ha.1
  have h3 : (1-xs.sum)^2 ≤ 1 := pow_le_one₀ (by linarith [ha.2]) (by linarith)
  have h4 : (M-L)*(1-xs.sum)^2 ≤ M-L := mul_le_of_le_one_right (by linarith) h3
  linarith

theorem value_continuous : Continuous V := by
  refine continuous_iff_continuousAt.mpr fun L => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε,hε,fun {M} hM => lt_of_le_of_lt ?_ hM⟩
  rw [Real.dist_eq,Real.dist_eq]
  rcases le_total L M with h | h
  · rw [abs_of_nonneg (by linarith [value_mono h]),abs_of_nonneg (by linarith)]
    linarith [value_lipschitz h]
  · rw [abs_of_nonpos (by linarith [value_mono h]),abs_of_nonpos (by linarith)]
    linarith [value_lipschitz h]

theorem table_scale (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i) (hdm : ∀ᶠ i in l, d i ≤ m i)
    {Λ : ℝ} (h : Tendsto (fun i => log (m i:ℝ)/(8*(d i:ℝ)^2)) l (𝓝 Λ)) :
    Tendsto (fun i => tableCost (m i) (d i)/√(m i:ℝ)) l (𝓝 (2*√(V Λ))) := by
  have h1 : Tendsto (fun i => 2*√(V (log (m i:ℝ)/(8*(d i:ℝ)^2)))) l (𝓝 (2*√(V Λ))) :=
    (((value_continuous.tendsto Λ).comp h).sqrt).const_mul 2
  have h2 := (table_limit hm hd hdm).mul h1
  rw [one_mul] at h2
  refine h2.congr' ?_
  filter_upwards [hm.eventually_gt_atTop 0] with i h3
  have h4 := tableLead_pos (d:=d i) h3
  have hR : 0 < √(m i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr h3)
  have h5 : tableLead (m i) (d i) = √(m i:ℝ)*(2*√(V (log (m i:ℝ)/(8*(d i:ℝ)^2)))) := by
    unfold tableLead; rw [sqrt_mul (Nat.cast_nonneg _)]; ring
  rw [div_mul_eq_mul_div,div_eq_div_iff h4.ne' hR.ne',h5]
  ring

/-- Corollary 2, part (ii). -/
theorem table_middle (hm : Tendsto m l atTop) (hdm : ∀ᶠ i in l, d i ≤ m i) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun i => (d i:ℝ)/√(log (m i))) l (𝓝 c)) :
    Tendsto (fun i => tableCost (m i) (d i)/√(m i:ℝ)) l (𝓝 (2*√(V (1/(8*c^2))))) ∧
      2*√(V 0) < 2*√(V (1/(8*c^2))) := by
  have hL : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp (real_top hm)
  have hd : ∀ᶠ i in l, 0 < d i := by
    filter_upwards [h.eventually_const_lt hc] with i h1
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0,Nat.cast_zero,zero_div] at h1
    exact lt_irrefl _ h1
  constructor
  · refine table_scale hm hd hdm ?_
    have h1 : Tendsto (fun i => 1/(8*((d i:ℝ)/√(log (m i)))^2)) l (𝓝 (1/(8*c^2))) :=
      tendsto_const_nhds.div ((h.pow 2).const_mul 8) (by positivity)
    refine h1.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0,hd] with i h2 h3
    have : (0:ℝ) < d i := Nat.cast_pos.mpr h3
    rw [div_pow,sq_sqrt h2.le]
    field_simp
  · have := value_positive (show 0 < 1/(8*c^2) by positivity)
    have := sqrt_lt_sqrt value_pos.le this
    linarith

/-- Corollary 2, part (iii). -/
theorem table_iff (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i) (hdm : ∀ᶠ i in l, d i ≤ m i) :
    Tendsto (fun i => tableCost (m i) (d i)/(2*√(V 0*m i))) l (𝓝 1) ↔
      Tendsto (fun i => (d i:ℝ)/√(log (m i))) l atTop := by
  have hL : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp (real_top hm)
  have hv := value_pos
  have hsv : 0 < √(V 0) := sqrt_pos.mpr hv
  have e1 (i) : tableCost (m i) (d i)/(2*√(V 0*m i)) =
      tableCost (m i) (d i)/√(m i:ℝ)/(2*√(V 0)) := by
    rw [sqrt_mul hv.le,div_div]; congr 1; ring
  constructor
  · intro h
    rw [tendsto_atTop]
    intro K
    set K' := max K 1 with hK
    have hK0 : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
    have h1 := value_positive (show 0 < 1/(8*K'^2) by positivity)
    obtain ⟨ρ,hρ,hρ1⟩ := exists_between (sqrt_lt_sqrt hv.le h1)
    have hρ0 := hsv.trans hρ
    obtain ⟨ε,hε,hε1⟩ := exists_between
      (show 0 < 1-ρ/√(V (1/(8*K'^2))) by rw [sub_pos,div_lt_one (hρ0.trans hρ1)]; exact hρ1)
    have hs : 0 < √(V (1/(8*K'^2))) := hρ0.trans hρ1
    have hε2 : ε < 1 := hε1.trans (by linarith [div_pos hρ0 hs])
    filter_upwards [hm.eventually (table_lower hε hε2),hd,hm.eventually_gt_atTop 0,
      hL.eventually_gt_atTop 0,h.eventually_lt_const (show 1 < ρ/√(V 0) from (one_lt_div hsv).mpr hρ)]
      with i a1 a2 a3 a4 a5
    by_contra hn
    have hR : 0 < √(m i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr a3)
    have hsl : 0 < √(log (m i:ℝ)) := sqrt_pos.mpr a4
    have hdK : (d i:ℝ) ≤ K'*√(log (m i)) := by
      rw [← div_le_iff₀ hsl]; exact (not_le.mp hn).le.trans (le_max_left _ _)
    have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr a2
    have h2 : 1/(8*K'^2) ≤ log (m i:ℝ)/(8*(d i:ℝ)^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h7 := pow_le_pow_left₀ hd'.le hdK 2
      rw [mul_pow,sq_sqrt a4.le] at h7
      linarith
    have h3 : 2*(ρ*√(m i:ℝ)) ≤ tableCost (m i) (d i) := by
      refine le_trans ?_ (a1 (d i) a2)
      have h4 : ρ ≤ (1-ε)*√(V (1/(8*K'^2))) := by
        rw [← div_le_iff₀ hs]; linarith
      calc 2*(ρ*√(m i:ℝ)) ≤ 2*((1-ε)*√(V (1/(8*K'^2)))*√(m i:ℝ)) := by gcongr
        _ = (1-ε)*(2*√((m i:ℝ)*V (1/(8*K'^2)))) := by rw [sqrt_mul (Nat.cast_nonneg _)]; ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          gcongr
          exact value_mono h2
    rw [e1,div_div,div_lt_div_iff₀ (by positivity) hsv] at a5
    have h5 := mul_le_mul_of_nonneg_right h3 hsv.le
    linarith
  · intro h
    have h1 : Tendsto (fun i => log (m i:ℝ)/(8*(d i:ℝ)^2)) l (𝓝 0) := by
      have h2 : Tendsto (fun i => 1/(8*((d i:ℝ)/√(log (m i)))^2)) l (𝓝 0) :=
        tendsto_const_nhds.div_atTop (((tendsto_pow_atTop two_ne_zero).comp h).const_mul_atTop
          (by norm_num))
      refine h2.congr' ?_
      filter_upwards [hL.eventually_gt_atTop 0,hd] with i h2 h3
      have : (0:ℝ) < d i := Nat.cast_pos.mpr h3
      rw [div_pow,sq_sqrt h2.le]
      field_simp
    have h2 := (table_scale hm hd hdm h1).div_const (2*√(V 0))
    rw [div_self (by positivity)] at h2
    simpa only [e1] using h2

#print axioms JointRanks.Degree.table_limit
#print axioms JointRanks.Degree.table_few
#print axioms JointRanks.Degree.table_middle
#print axioms JointRanks.Degree.table_iff
end JointRanks.Degree
