import SeparateLimit

/-! As many voters as candidates. If d → ∞ and d = o(log m), the best guaranteed overlap on
almost extreme electorates can be as small as (1+o(1))·m^(-1/(2(d-1))). -/
noncomputable section
namespace JointRanks.Predict
open Finset Real Filter Topology JointRanks.Rankings JointRanks.Stationary
variable {ι : Type} {l : Filter ι} {m d : ι → ℕ}

/-- The alphabet size for n = m. -/
theorem letters_equal {m d : ℕ} (hm : 0 < m) :
    letters m m d = exp ((log m/2-log (2*√(V 0)))/((d:ℝ)-1)) := by
  have hC := value_pos
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hc : 0 < √(V 0) := sqrt_pos.mpr hC
  have hw : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have h1 : typical m m = √m/(2*√(V 0)) := by
    have h2 : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
    rw [typical,sqrt_mul hC.le,div_eq_div_iff (by positivity) (by positivity)]
    calc (m:ℝ)*(2*√(V 0)) = √m*√m*(2*√(V 0)) := by rw [h2]
      _ = _ := by ring
  rw [letters,rpow_def_of_pos (typical_pos hm hm),h1,log_div hw.ne' (by positivity),
    log_sqrt hm'.le,mul_one_div]

theorem separation_equal (hd : Tendsto d l atTop)
    (hs : Tendsto (fun i => log (m i)/(d i:ℝ)) l atTop) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, Family δ ((1+δ)*(m i:ℝ)^(-(1/(2*((d i:ℝ)-1))))) (m i) (m i) (d i) := by
  obtain ⟨c,hc⟩ : ∃ c, c = log (2*√(V 0)) := ⟨_,rfl⟩
  have hd' : Tendsto (fun i => (d i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd
  have hlog : Tendsto (fun i => log (m i:ℝ)) l atTop := by
    refine tendsto_atTop_mono' l ?_ hd'
    filter_upwards [hs.eventually_ge_atTop 1,hd.eventually_ge_atTop 1] with i h1 h2
    have h3 : (0:ℝ) < d i := Nat.cast_pos.mpr h2
    rwa [one_le_div h3] at h1
  have hpos : ∀ᶠ i in l, 0 < m i := by
    filter_upwards [hlog.eventually_gt_atTop 0] with i h1
    rcases Nat.eq_zero_or_pos (m i) with h2 | h2
    · rw [h2] at h1; simp at h1
    · exact h2
  have hexp : Tendsto (fun i => log (m i:ℝ)*exp (-(log (m i:ℝ)/2))) l (𝓝 0) := by
    have h1 := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (hlog.atTop_div_const two_pos)).const_mul 2
    rw [mul_zero] at h1
    refine h1.congr fun i => ?_
    simp only [Function.comp_apply,pow_one]; ring
  have hle : ∀ᶠ i in l, (d i:ℝ) ≤ log (m i) := by
    filter_upwards [hs.eventually_ge_atTop 1,hd.eventually_ge_atTop 1] with i h1 h2
    rwa [one_le_div (Nat.cast_pos.mpr h2)] at h1
  have hdm : ∀ᶠ i in l, d i < m i := by
    filter_upwards [hle,hpos] with i h1 h2
    have h3 := log_le_sub_one_of_pos (Nat.cast_pos.mpr h2 : (0:ℝ) < m i)
    have h4 : (d i:ℝ) < m i := by linarith
    exact_mod_cast h4
  have hroom : Tendsto (fun i => (log (m i:ℝ)/2-c)/((d i:ℝ)-1)) l atTop := by
    have h1 : Tendsto (fun i => log (m i:ℝ)/d i/4) l atTop := hs.atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' l ?_ h1
    filter_upwards [hlog.eventually_ge_atTop (4*|c|),hd'.eventually_ge_atTop 2] with i h2 h3
    have := le_abs_self c
    have := abs_nonneg c
    rw [div_div,div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hb : Tendsto (fun i => letters (m i) (m i) (d i)) l atTop := by
    refine (tendsto_exp_atTop.comp hroom).congr' ?_
    filter_upwards [hpos] with i h1
    rw [letters_equal h1,hc]; rfl
  have hsmall : ∀ᶠ i in l, letters (m i) (m i) (d i) ≤ exp (log (m i:ℝ)/8) := by
    filter_upwards [hpos,hlog.eventually_ge_atTop (4*|c|),hd'.eventually_ge_atTop 9] with i h1 h2 h3
    rw [letters_equal h1,← hc]
    refine exp_le_exp.mpr ?_
    have := neg_abs_le c
    have := abs_nonneg c
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  have hmexp : ∀ᶠ i in l, (m i:ℝ) = exp (log (m i:ℝ)) := by
    filter_upwards [hpos] with i h1
    rw [exp_log (Nat.cast_pos.mpr h1)]
  have hb1 : Tendsto (fun i => letters (m i) (m i) (d i)^2/√(m i:ℝ)) l (𝓝 0) := by
    have h1 : Tendsto (fun i => exp (-(log (m i:ℝ)/4))) l (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hlog.atTop_div_const (by norm_num))
    refine squeeze_zero' (.of_forall fun i => by positivity) ?_ h1
    filter_upwards [hpos,hsmall,hmexp] with i h2 h3 h4
    have h5 : √(m i:ℝ) = exp (log (m i:ℝ)/2) := by rw [exp_half,← h4]
    have h6 : 0 ≤ letters (m i) (m i) (d i) := (rpow_pos_of_pos (typical_pos h2 h2) _).le
    rw [h5,div_le_iff₀ (exp_pos _),← exp_add]
    calc _ ≤ exp (log (m i:ℝ)/8)^2 := pow_le_pow_left₀ h6 h3 2
      _ = exp (-(log (m i:ℝ)/4)+log (m i:ℝ)/2) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  have hb2 : Tendsto (fun i => letters (m i) (m i) (d i)*d i/m i) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hexp
    · filter_upwards [hpos] with i h2
      have h6 : 0 ≤ letters (m i) (m i) (d i) := (rpow_pos_of_pos (typical_pos h2 h2) _).le
      positivity
    · filter_upwards [hpos,hsmall,hle,hlog.eventually_ge_atTop 0] with i h2 h3 h4 h5
      have hm' : (0:ℝ) < m i := Nat.cast_pos.mpr h2
      rw [div_le_iff₀ hm']
      calc letters (m i) (m i) (d i)*d i ≤ exp (log (m i:ℝ)/2)*log (m i) :=
            mul_le_mul (h3.trans (exp_le_exp.mpr (by linarith))) h4 (Nat.cast_nonneg _) (exp_pos _).le
        _ = log (m i:ℝ)*exp (-(log (m i:ℝ)/2))*exp (log (m i:ℝ)) := by
            rw [mul_assoc,← exp_add,mul_comm]; congr 2; ring
        _ = _ := by rw [exp_log hm']
  have hδ2 : 0 < δ/2 := half_pos hδ
  have hcorr : Tendsto (fun i => (1+δ/2)*exp (c/((d i:ℝ)-1))) l (𝓝 ((1+δ/2)*1)) := by
    have h1 : Tendsto (fun i => c/((d i:ℝ)-1)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right l (-1) hd')
    have h2 := (continuous_exp.tendsto 0).comp h1
    rw [exp_zero] at h2
    exact h2.const_mul _
  filter_upwards [separation_sharp hd hdm hpos hb hb1 hb2 hδ2,hpos,
    hcorr.eventually (ge_mem_nhds (show (1+δ/2)*1 < 1+δ by linarith)),
    hd'.eventually_ge_atTop 2] with i h1 h2 h3 h4
  refine h1.mono (by linarith) ?_
  have hm' : (0:ℝ) < m i := Nat.cast_pos.mpr h2
  have h5 : (d i:ℝ)-1 ≠ 0 := by linarith
  have h6 : (1:ℝ)/letters (m i) (m i) (d i) = exp (c/((d i:ℝ)-1))*(m i:ℝ)^(-(1/(2*((d i:ℝ)-1)))) := by
    rw [letters_equal h2,← hc,one_div,← exp_neg,rpow_def_of_pos hm',← exp_add]
    congr 1
    field_simp
    ring
  rw [← mul_one_div,h6,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (by positivity)

#print axioms JointRanks.Predict.separation_equal
end JointRanks.Predict
