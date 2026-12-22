import GapDesign
import BudgetLimits
import UniformOrder

/-! The constant of complete rankings is reached only when the number of ballots,
or of single reads, exceeds every multiple of √m. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare JointRanks.Rankings
variable {ι : Type} {l : Filter ι} {m T N : ι → ℕ}

theorem full_split (n : ℕ) : 2*√(V 0*n) = 2*√(V 0)*√n := by
  rw [sqrt_mul value_pos.le]; ring

/-- A cost that stays above 2√(Cm) whenever the resource is at most τ√m. -/
theorem forced_large {D : ι → ℝ} (hm : Tendsto m l atTop)
    (hD : ∀ τ : ℝ, 0 < τ → ∃ B, 2*√(V 0) < B ∧ ∀ᶠ i in l, (T i:ℝ) ≤ τ*√(m i) → B*√(m i) ≤ D i)
    (h : Tendsto (fun i => D i/(2*√(V 0*m i))) l (𝓝 1)) :
    Tendsto (fun i => (T i:ℝ)/√(m i)) l atTop := by
  refine tendsto_atTop.mpr fun τ => ?_
  obtain ⟨B,hB,hb⟩ := hD (max τ 1) (by positivity)
  have hv := sqrt_pos.mpr value_pos
  have h1 : 1 < B/(2*√(V 0)) := by rwa [lt_div_iff₀ (by positivity),one_mul]
  filter_upwards [h.eventually_lt_const h1,hb,(real_top hm).eventually (eventually_gt_atTop 0)]
    with i h2 h3 h4
  have hs := sqrt_pos.mpr h4
  by_contra hc
  rw [not_le,div_lt_iff₀ hs] at hc
  have h5 := h3 (hc.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le))
  rw [full_split,div_lt_div_iff₀ (by positivity) (by positivity)] at h2
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2*√(V 0))
  linarith

theorem sample_strict (hm : Tendsto m l atTop) {τ : ℝ} (hτ : 0 < τ) : ∃ B, 2*√(V 0) < B ∧
    ∀ᶠ i in l, (T i:ℝ) ≤ τ*√(m i) → B*√(m i) ≤ sampleCost (m i) (T i) := by
  obtain ⟨B,h1,h2⟩ := strict_gap hτ
  exact ⟨B,h1,(hm.eventually h2).mono fun i h => h (T i) _ (by simp [perDraw])⟩

theorem budget_strict (hm : Tendsto m l atTop) {τ : ℝ} (hτ : 0 < τ) : ∃ B, 2*√(V 0) < B ∧
    ∀ᶠ i in l, (N i:ℝ) ≤ τ*√(m i) → B*√(m i) ≤ readCost (m i) (N i) := by
  obtain ⟨B,h1,h2⟩ := strict_gap hτ
  exact ⟨B,h1,(hm.eventually h2).mono fun i h => h (N i) _ (by simp [altogether])⟩

/-- Theorem 2, last equivalent. -/
theorem sample_iff (hm : Tendsto m l atTop) :
    Tendsto (fun i => sampleCost (m i) (T i)/(2*√(V 0*m i))) l (𝓝 1) ↔
      Tendsto (fun i => (T i:ℝ)/√(m i)) l atTop :=
  ⟨forced_large hm fun _ h => sample_strict hm h,sample_large hm⟩

/-- Theorem 4, last equivalent. -/
theorem budget_iff (hm : Tendsto m l atTop) :
    Tendsto (fun i => readCost (m i) (N i)/(2*√(V 0*m i))) l (𝓝 1) ↔
      Tendsto (fun i => (N i:ℝ)/√(m i)) l atTop :=
  ⟨forced_large hm fun _ h => budget_strict hm h,budget_large hm⟩

/-- Theorem 2, the strict gap at a fixed multiple of √m. -/
theorem sample_liminf {τ : ℝ} (hτ : 0 < τ) :
    1 < liminf (fun m : ℕ => sampleCost m ⌈τ*√m⌉₊/(2*√(V 0*m))) atTop := by
  have hM := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hv := sqrt_pos.mpr value_pos
  obtain ⟨B,h1,h2⟩ := sample_strict (m:=fun m : ℕ => m) (T:=fun m => ⌈τ*√m⌉₊) tendsto_id
    (add_pos hτ one_pos)
  have h3 : 1 < B/(2*√(V 0)) := by rwa [lt_div_iff₀ (by positivity),one_mul]
  refine h3.trans_le (le_liminf_of_le ?_ ?_)
  · obtain ⟨c,C,hc,hC⟩ := sample_order
    refine IsBoundedUnder.isCoboundedUnder_ge (Filter.isBoundedUnder_of_eventually_le
      (a:=max C 0*√(1+log⁺ (1/τ))/(2*√(V 0))) ?_)
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
    have hs := sqrt_pos.mpr hm'
    have hT : 0 < ⌈τ*√(m:ℝ)⌉₊ := Nat.ceil_pos.mpr (by positivity)
    rw [full_split,div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 := (hC m _ hm hT).2
    rw [order_split] at h4
    have h5 : √(m:ℝ)/⌈τ*√(m:ℝ)⌉₊ ≤ 1/τ := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr hT) hτ]
      linarith [Nat.le_ceil (τ*√(m:ℝ))]
    have h6 : √(1+log⁺ (√(m:ℝ)/⌈τ*√(m:ℝ)⌉₊)) ≤ √(1+log⁺ (1/τ)) :=
      sqrt_le_sqrt (by gcongr)
    have h7 : sampleCost m ⌈τ*√(m:ℝ)⌉₊ ≤ max C 0*(√m*√(1+log⁺ (1/τ))) :=
      h4.trans (mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left h6 hs.le)
        (by positivity) (le_max_right _ _))
    calc _ ≤ max C 0*(√m*√(1+log⁺ (1/τ)))*(2*√(V 0)) := by gcongr
      _ = _ := by ring
  · filter_upwards [h2,hM.eventually (eventually_ge_atTop 1)] with m h4 h5
    have hs : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr h5
    have h6 := h4 (by linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ τ*√(m:ℝ))).le])
    rw [full_split,div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ = B*√m*(2*√(V 0)) := by ring
      _ ≤ _ := by gcongr

theorem scale_half (m : ℕ) : √((m:ℝ)*log m/2) = 1/√2*√((m:ℝ)*log m) := by
  rw [sqrt_div' _ (by norm_num)]; ring

/-- At most m^(1/4) reads are no better than one. -/
theorem power_reads_low {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1/4) :
    Tendsto (fun m : ℕ => readCost m ⌊(m:ℝ)^α⌋₊/√((m:ℝ)*log m)) atTop (𝓝 (1/√2)) := by
  have hM := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hm1 := hM.eventually (eventually_gt_atTop 1)
  have h2 := budget_small (m:=fun m : ℕ => m) (N:=fun m => ⌊(m:ℝ)^α⌋₊) tendsto_id
    (hm1.mono fun m hm => Nat.le_floor (by simpa using one_le_rpow hm.le h0)) (by
      have h3 : Tendsto (fun m : ℕ => 1/√(log (m:ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp hM))
      refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ h3
      filter_upwards [hm1] with m hm
      have hm' : (0:ℝ) < m := by linarith
      have hl := sqrt_pos.mpr (log_pos hm)
      have hs := sqrt_pos.mpr hm'
      have h4 : (⌊(m:ℝ)^α⌋₊:ℝ)^2 ≤ √m := by
        calc _ ≤ ((m:ℝ)^α)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _)
              (Nat.floor_le (rpow_nonneg hm'.le _)) 2
          _ = (m:ℝ)^(α*2) := by rw [rpow_mul hm'.le]; norm_num
          _ ≤ (m:ℝ)^(1/2:ℝ) := rpow_le_rpow_of_exponent_le hm.le (by linarith)
          _ = _ := (sqrt_eq_rpow _).symm
      rw [sqrt_mul hm'.le,div_le_div_iff₀ (by positivity) hl]
      calc _ ≤ √(m:ℝ)*√(log m) := by gcongr
        _ = _ := by ring)
  have h3 := h2.mul_const (1/√2)
  rw [one_mul] at h3
  refine h3.congr fun m => ?_
  rw [scale_half]
  have : √(2:ℝ) ≠ 0 := by positivity
  rcases eq_or_ne (√((m:ℝ)*log m)) 0 with h | h
  · simp [h]
  · field_simp

/-- Between m^(1/4) and √m reads the constant falls with the exponent. -/
theorem power_reads_high {α : ℝ} (h0 : 1/4 < α) (h1 : α < 1/2) :
    Tendsto (fun m : ℕ => readCost m ⌊(m:ℝ)^α⌋₊/√((m:ℝ)*log m)) atTop (𝓝 √(1/2-α)) := by
  have hM := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hp : Tendsto (fun m : ℕ => (m:ℝ)^α) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp hM
  have hfl : Tendsto (fun m : ℕ => (⌊(m:ℝ)^α⌋₊:ℝ)/(m:ℝ)^α) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R:=ℝ)).comp hp
  have hm1 := hM.eventually (eventually_gt_atTop 1)
  have hq : 0 < 1/2-α := by linarith
  have hsplit : ∀ᶠ m : ℕ in atTop, √(m:ℝ)/⌊(m:ℝ)^α⌋₊ =
      (m:ℝ)^(1/2-α)*((⌊(m:ℝ)^α⌋₊:ℝ)/(m:ℝ)^α)⁻¹ := by
    filter_upwards [hm1] with m hm
    have h2 : 0 < (m:ℝ)^α := rpow_pos_of_pos (by linarith) α
    rw [rpow_sub (by linarith),← sqrt_eq_rpow,inv_div]
    field_simp
  have hinv := hfl.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hR : Tendsto (fun m : ℕ => √(m:ℝ)/⌊(m:ℝ)^α⌋₊) atTop atTop := by
    refine Tendsto.congr' (hsplit.mono fun _ h => h.symm) ?_
    exact ((tendsto_rpow_atTop hq).comp hM).atTop_mul_pos one_pos hinv
  have hT : ∀ᶠ m : ℕ in atTop, 2 ≤ ⌊(m:ℝ)^α⌋₊ :=
    (tendsto_nat_floor_atTop.comp hp).eventually (eventually_ge_atTop 2)
  -- the budget lies above the scale (m log m)^(1/4)
  have hN : Tendsto (fun m : ℕ => (⌊(m:ℝ)^α⌋₊:ℝ)^2/√((m:ℝ)*log m)) atTop atTop := by
    have hq' : 0 < 2*α-1/2 := by linarith
    have e1 : Tendsto (fun m : ℕ => √(log (m:ℝ))/(m:ℝ)^(2*α-1/2)) atTop (𝓝 0) := by
      have e2 : Tendsto (fun m : ℕ => log (m:ℝ)/(m:ℝ)^(2*(2*α-1/2))) atTop (𝓝 0) :=
        ((isLittleO_log_rpow_atTop (by linarith)).tendsto_div_nhds_zero).comp hM
      have e3 := (continuous_sqrt.tendsto 0).comp e2
      rw [sqrt_zero] at e3
      refine e3.congr' ?_
      filter_upwards [hm1] with m hm
      have hm' : (0:ℝ) < m := by linarith
      simp only [Function.comp]
      rw [sqrt_div (log_pos hm).le]
      congr 1
      rw [mul_comm 2 (2*α-1/2),rpow_mul hm'.le]
      norm_num
      exact sqrt_sq (rpow_nonneg hm'.le _)
    have e4 : Tendsto (fun m : ℕ => (√(log (m:ℝ))/(m:ℝ)^(2*α-1/2))⁻¹) atTop atTop := by
      refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨e1,?_⟩)
      filter_upwards [hm1] with m hm
      exact div_pos (sqrt_pos.mpr (log_pos hm)) (rpow_pos_of_pos (by linarith) _)
    have e5 := e4.atTop_mul_pos one_pos (by simpa using hfl.pow 2)
    refine e5.congr' ?_
    filter_upwards [hm1] with m hm
    have hm' : (0:ℝ) < m := by linarith
    have hl := sqrt_pos.mpr (log_pos hm)
    have hs := sqrt_pos.mpr hm'
    have h2 : 0 < (m:ℝ)^α := rpow_pos_of_pos hm' α
    have e6 : (m:ℝ)^(2*α-1/2) = ((m:ℝ)^α)^2/√m := by
      rw [rpow_sub hm',← sqrt_eq_rpow,mul_comm 2 α,rpow_mul hm'.le]; norm_num
    rw [e6,sqrt_mul hm'.le]
    field_simp
  have key := budget_medium hR hN
  have hlog : Tendsto (fun m : ℕ => log (√(m:ℝ)/⌊(m:ℝ)^α⌋₊)/log m) atTop (𝓝 (1/2-α)) := by
    have h2 : Tendsto (fun m : ℕ => log (((⌊(m:ℝ)^α⌋₊:ℝ)/(m:ℝ)^α)⁻¹)/log m) atTop (𝓝 0) :=
      ((continuousAt_log one_ne_zero).tendsto.comp hinv).div_atTop (tendsto_log_atTop.comp hM)
    have h4 := h2.const_add (1/2-α)
    rw [add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hsplit,hm1,hT] with m h5 hm hT
    have hm' : (0:ℝ) < m := by linarith
    have hl := log_pos hm
    have h6 : 0 < (m:ℝ)^α := rpow_pos_of_pos hm' α
    have h7 : (0:ℝ) < ⌊(m:ℝ)^α⌋₊ := Nat.cast_pos.mpr (by omega)
    rw [h5,log_mul (rpow_pos_of_pos hm' _).ne' (by positivity),log_rpow hm',add_div,
      mul_div_cancel_right₀ _ hl.ne']
  have h8 := key.mul ((continuous_sqrt.tendsto _).comp hlog)
  rw [one_mul] at h8
  refine h8.congr' ?_
  filter_upwards [hm1,hR.eventually (eventually_gt_atTop 1)] with m hm h3
  have hm' : (0:ℝ) < m := by linarith
  have h4 := sqrt_pos.mpr (log_pos hm)
  have h5 := sqrt_pos.mpr (log_pos h3)
  have hs := sqrt_pos.mpr hm'
  simp only [Function.comp]
  rw [sqrt_div (log_pos h3).le,sqrt_mul hm'.le,sqrt_mul hm'.le]
  field_simp

#print axioms JointRanks.Reading.sample_iff
#print axioms JointRanks.Reading.budget_iff
#print axioms JointRanks.Reading.sample_liminf
#print axioms JointRanks.Reading.power_reads_low
#print axioms JointRanks.Reading.power_reads_high
end JointRanks.Reading
