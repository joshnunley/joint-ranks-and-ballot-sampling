import RareMany
import SampleUpper

/-! Leading constants for complete ballots when the number of draws has smaller
order than the square root of the number of candidates. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare
variable {ι : Type} {l : Filter ι} {m T : ι → ℕ}

theorem ratio_one {D s : ι → ℝ} (hs : ∀ᶠ i in l, 0 < s i)
    (h1 : ∀ c : ℝ, c < 1 → ∀ᶠ i in l, c*s i ≤ D i)
    (h2 : ∀ c : ℝ, 1 < c → ∀ᶠ i in l, D i ≤ c*s i) : Tendsto (fun i => D i/s i) l (𝓝 1) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨c,h3,h4⟩ := exists_between ha
    filter_upwards [hs,h1 c h4] with i hs h
    exact h3.trans_le ((le_div_iff₀ hs).mpr h)
  · intro a ha
    obtain ⟨c,h3,h4⟩ := exists_between ha
    filter_upwards [hs,h2 c h3] with i hs h
    exact ((div_le_iff₀ hs).mpr h).trans_lt h4

theorem upper_limit {D g : ι → ℝ} (hg : Tendsto g l atTop) {B : ℝ} (_hB : 0 ≤ B)
    (h : ∀ᶠ i in l, D i ≤ √((m i:ℝ)*(g i+2)) + B*√(m i)) {c : ℝ} (hc : 1 < c) :
    ∀ᶠ i in l, D i ≤ c*√((m i:ℝ)*g i) := by
  have hz : Tendsto (fun i => (√2+B)/√(g i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hg)
  filter_upwards [h,hg.eventually (eventually_gt_atTop 0),
    hz.eventually (gt_mem_nhds (show 0 < c-1 by linarith))] with i h h0 h1
  have hs : 0 < √(g i) := sqrt_pos.mpr h0
  rw [div_lt_iff₀ hs] at h1
  have hm : (0:ℝ) ≤ m i := Nat.cast_nonneg _
  have h2 : √(g i+2) ≤ √(g i)+√2 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have e1 := sq_sqrt h0.le
    have e2 := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [mul_nonneg hs.le (sqrt_nonneg (2:ℝ))]
  rw [sqrt_mul hm] at h ⊢
  have h3 : √(g i+2)+B ≤ c*√(g i) := by linarith
  calc D i ≤ √(m i:ℝ)*(√(g i+2)+B) := by linarith
    _ ≤ √(m i:ℝ)*(c*√(g i)) := mul_le_mul_of_nonneg_left h3 (sqrt_nonneg _)
    _ = _ := by ring

theorem H_root {x : ℝ} (hx : 1 ≤ x) : H ⌈√x⌉₊ ≤ log x/2+2 := by
  have h1 : 1 ≤ √x := one_le_sqrt.mpr hx
  have h2 : (⌈√x⌉₊:ℝ) ≤ 2*√x := by linarith [Nat.ceil_lt_add_one (sqrt_nonneg x)]
  have h3 : (0:ℝ) < ⌈√x⌉₊ := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
  have h4 := log_le_log h3 h2
  rw [log_mul (by norm_num) (by linarith),log_sqrt (by linarith)] at h4
  have := H_le_log ⌈√x⌉₊
  have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith

theorem perDraw_all (m T : ℕ) (S : Asked T m) : perDraw m S := fun j => by
  have := card_le_univ (S j)
  rwa [Fintype.card_fin] at this

/-- Reading less cannot help. -/
theorem sampleCost_le {m T d : ℕ} (hm : 0 < m) : sampleCost m T ≤ drawCost m T d :=
  distortion_mono hm (fun _ => by simp) fun S _ => perDraw_all m T S

theorem draw_harmonic {m T d : ℕ} (hm : 0 < m) (hT : 0 < T) (hd : 0 < d) {h : ℕ} (hh : 0 < h) :
    earlyDraw m T d ≤ √((m:ℝ)*H h) + m/h :=
  harmonic_upper hm (fun _ => by simp) ⟨0,hT⟩ (fun r i => by
    dsimp only
    split
    · rw [card_singleton]; omega
    · simp) hh

/-- One ballot, read at any number of positions, for any cost between the one of all rules and
the one of rules with positions chosen in advance. -/
theorem one_draw_any (hm : Tendsto m l atTop) {d : ι → ℕ} (hd : ∀ᶠ i in l, 0 < d i) {S : ι → ℝ}
    (hS : ∀ᶠ i in l, drawCost (m i) 1 (d i) ≤ S i ∧ S i ≤ earlyDraw (m i) 1 (d i)) :
    Tendsto (fun i => S i/√((m i:ℝ)*(log (m i)/2))) l (𝓝 1) := by
  have hM := real_top hm
  have hg : Tendsto (fun i => log (m i:ℝ)/2) l atTop :=
    (tendsto_log_atTop.comp hM).atTop_div_const (by norm_num)
  have hm1 := hM.eventually (eventually_ge_atTop 1)
  refine ratio_one ?_ (fun c hc => ?_) fun c hc => ?_
  · filter_upwards [hm1,hg.eventually (eventually_gt_atTop 0)] with i h1 h2
    exact sqrt_pos.mpr (mul_pos (by linarith) h2)
  · filter_upwards [single_lower hm hc,hm1,hS] with i h1 h2 h3
    exact (h1.trans (sampleCost_le (Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one h2)))).trans h3.1
  · refine upper_limit (B:=1) hg zero_le_one ?_ hc
    filter_upwards [hm1,hd,hS] with i h1 h2 h3
    have h0 : (0:ℝ) < m i := by linarith
    have hs : 0 < √(m i:ℝ) := sqrt_pos.mpr h0
    have hc : 0 < ⌈√(m i:ℝ)⌉₊ := Nat.ceil_pos.mpr hs
    refine h3.2.trans ((draw_harmonic (Nat.cast_pos.mp h0) one_pos h2 hc).trans (add_le_add ?_ ?_))
    · exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (H_root h1) h0.le)
    · rw [one_mul,div_le_iff₀ (Nat.cast_pos.mpr hc)]
      calc (m i:ℝ) = √(m i:ℝ)*√(m i:ℝ) := (mul_self_sqrt h0.le).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hs.le

theorem one_draw (hm : Tendsto m l atTop) {d : ι → ℕ} (hd : ∀ᶠ i in l, 0 < d i) :
    Tendsto (fun i => drawCost (m i) 1 (d i)/√((m i:ℝ)*(log (m i)/2))) l (𝓝 1) :=
  one_draw_any hm hd ((hm.eventually_gt_atTop 0).mono fun _ h => ⟨le_rfl,draw_early h⟩)

/-- At least two ballots, of smaller order than the root of the field. -/
theorem few_draws_any (hT : ∀ᶠ i in l, 2 ≤ T i)
    (hR : Tendsto (fun i => √(m i:ℝ)/T i) l atTop) {S : ι → ℝ}
    (hS : ∀ᶠ i in l, sampleCost (m i) (T i) ≤ S i ∧ S i ≤ earlyDraw (m i) (T i) (m i)) :
    Tendsto (fun i => S i/√((m i:ℝ)/2*log (√(m i:ℝ)/T i))) l (𝓝 1) := by
  have hm := scarcity_field hR
  have hM := real_top hm
  have hg : Tendsto (fun i => log (√(m i:ℝ)/T i)/2) l atTop :=
    (tendsto_log_atTop.comp hR).atTop_div_const (by norm_num)
  have he (i) : (m i:ℝ)/2*log (√(m i:ℝ)/T i) = (m i:ℝ)*(log (√(m i:ℝ)/T i)/2) := by ring
  simp only [he]
  refine ratio_one ?_ (fun c hc => ((many_lower hR hc).and hS).mono fun i h => h.1.trans h.2.1)
    fun c hc => ?_
  · filter_upwards [hM.eventually (eventually_ge_atTop 1),
      hg.eventually (eventually_gt_atTop 0)] with i h1 h2
    exact sqrt_pos.mpr (mul_pos (by linarith) h2)
  · have ht : 0 ≤ tailTotal := by
      unfold tailTotal
      exact tsum_nonneg fun j => by unfold tailCost; positivity
    refine upper_limit (B:=tailTotal+1) hg (by linarith) ?_ hc
    filter_upwards [hm.eventually (eventually_ge_atTop 4),hT,
      hR.eventually (eventually_ge_atTop 1),hS] with i h1 h2 h3 h4
    have hx : 0 < √(√(m i:ℝ)/T i) := sqrt_pos.mpr (by linarith)
    refine h4.2.trans ((sample_upper h1 h2 (h:=⌈√(√(m i:ℝ)/T i)⌉₊) (Nat.ceil_pos.mpr hx) ?_
      (perDraw_all _ _)).trans (add_le_add_left ?_ _))
    · calc √(m i:ℝ)/T i = √(√(m i:ℝ)/T i)^2 := (sq_sqrt (by linarith)).symm
        _ ≤ _ := pow_le_pow_left₀ hx.le (Nat.le_ceil _) 2
    · exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (H_root h3) (Nat.cast_nonneg _))

theorem few_draws (hT : ∀ᶠ i in l, 2 ≤ T i)
    (hR : Tendsto (fun i => √(m i:ℝ)/T i) l atTop) :
    Tendsto (fun i => sampleCost (m i) (T i)/√((m i:ℝ)/2*log (√(m i:ℝ)/T i))) l (𝓝 1) :=
  few_draws_any hT hR (((scarcity_field hR).eventually_gt_atTop 0).mono fun _ h =>
    ⟨le_rfl,draw_early h⟩)

theorem ratio_congr {D s t : ι → ℝ} (h : Tendsto (fun i => D i/s i) l (𝓝 1))
    (hst : Tendsto (fun i => s i/t i) l (𝓝 1)) (hs : ∀ᶠ i in l, s i ≠ 0) :
    Tendsto (fun i => D i/t i) l (𝓝 1) := by
  have := h.mul hst
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [hs] with i hi
  rw [div_mul_div_comm,mul_comm (D i),mul_div_mul_left _ _ hi]

theorem root_cancel {a x y : ℝ} (ha : 0 < a) : √(a*x)/√(a*y) = √x/√y := by
  rw [sqrt_mul ha.le,sqrt_mul ha.le,mul_div_mul_left _ _ (sqrt_pos.mpr ha).ne']

/-- Equivalent logarithms give equivalent square roots. -/
theorem root_congr {g k : ι → ℝ} (hm : ∀ᶠ i in l, 0 < m i) (hk : ∀ᶠ i in l, 0 < k i)
    (h : Tendsto (fun i => g i/k i) l (𝓝 1)) :
    Tendsto (fun i => √((m i:ℝ)*g i)/√((m i:ℝ)*k i)) l (𝓝 1) := by
  have h1 := (continuous_sqrt.tendsto 1).comp h
  rw [sqrt_one] at h1
  refine h1.congr' ?_
  filter_upwards [hm,hk] with i hm hk
  have hm' : (0:ℝ) < m i := Nat.cast_pos.mpr hm
  simp only [Function.comp]
  rw [← sqrt_div' _ (by positivity),mul_div_mul_left _ _ hm'.ne']

/-- With m^β draws the leading constant decreases linearly in β under the root. -/
theorem power_draws {β : ℝ} (h0 : 0 < β) (h1 : β < 1/2) :
    Tendsto (fun m : ℕ => sampleCost m ⌊(m:ℝ)^β⌋₊/(√((m:ℝ)*((1-2*β)*log m))/2)) atTop (𝓝 1) := by
  have hM := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hp : Tendsto (fun m : ℕ => (m:ℝ)^β) atTop atTop := (tendsto_rpow_atTop h0).comp hM
  have hfl : Tendsto (fun m : ℕ => (⌊(m:ℝ)^β⌋₊:ℝ)/(m:ℝ)^β) atTop (𝓝 1) :=
    (tendsto_nat_floor_div_atTop (R:=ℝ)).comp hp
  have hm1 := hM.eventually (eventually_gt_atTop 1)
  have hq : 0 < 1/2-β := by linarith
  have hsplit : ∀ᶠ m : ℕ in atTop, √(m:ℝ)/⌊(m:ℝ)^β⌋₊ =
      (m:ℝ)^(1/2-β)*((⌊(m:ℝ)^β⌋₊:ℝ)/(m:ℝ)^β)⁻¹ := by
    filter_upwards [hm1] with m hm
    have h2 : 0 < (m:ℝ)^β := rpow_pos_of_pos (by linarith) β
    rw [rpow_sub (by linarith),← sqrt_eq_rpow]
    rw [inv_div]
    field_simp
  have hinv := hfl.inv₀ one_ne_zero
  rw [inv_one] at hinv
  have hR : Tendsto (fun m : ℕ => √(m:ℝ)/⌊(m:ℝ)^β⌋₊) atTop atTop := by
    refine Tendsto.congr' (hsplit.mono fun _ h => h.symm) ?_
    exact ((tendsto_rpow_atTop hq).comp hM).atTop_mul_pos one_pos hinv
  have hT : ∀ᶠ m : ℕ in atTop, 2 ≤ ⌊(m:ℝ)^β⌋₊ :=
    (tendsto_nat_floor_atTop.comp hp).eventually (eventually_ge_atTop 2)
  have key := few_draws hT hR
  have hlog : Tendsto (fun m : ℕ => log (√(m:ℝ)/⌊(m:ℝ)^β⌋₊)/((1/2-β)*log m)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun m : ℕ => log (((⌊(m:ℝ)^β⌋₊:ℝ)/(m:ℝ)^β)⁻¹)/((1/2-β)*log m))
        atTop (𝓝 0) := by
      have h3 := (continuousAt_log one_ne_zero).tendsto.comp hinv
      exact h3.div_atTop (Tendsto.const_mul_atTop hq (tendsto_log_atTop.comp hM))
    have h4 := h2.const_add 1
    rw [add_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hsplit,hm1,hT] with m h5 hm hT
    have hm' : (0:ℝ) < m := by linarith
    have hl := log_pos hm
    have h6 : 0 < (m:ℝ)^β := rpow_pos_of_pos hm' β
    have h7 : (0:ℝ) < ⌊(m:ℝ)^β⌋₊ := Nat.cast_pos.mpr (by omega)
    rw [h5,log_mul (rpow_pos_of_pos hm' _).ne' (by positivity),log_rpow hm',add_div,
      div_self (by positivity)]
  have hm0 : ∀ᶠ m : ℕ in atTop, 0 < m := eventually_gt_atTop 0
  have h8 : Tendsto (fun m : ℕ => √((m:ℝ)/2*log (√(m:ℝ)/⌊(m:ℝ)^β⌋₊))/
      (√((m:ℝ)*((1-2*β)*log m))/2)) atTop (𝓝 1) := by
    refine (root_congr (m:=fun m => m) hm0 ?_ hlog).congr' ?_
    · filter_upwards [hm1] with m hm
      exact mul_pos hq (log_pos hm)
    · filter_upwards with m
      have e1 : (m:ℝ)/2*log (√(m:ℝ)/⌊(m:ℝ)^β⌋₊) = (1/2)*((m:ℝ)*log (√(m:ℝ)/⌊(m:ℝ)^β⌋₊)) := by
        ring
      have e2 : √((m:ℝ)*((1-2*β)*log m))/2 = √((1/2)*((m:ℝ)*((1/2-β)*log m))) := by
        rw [show (1/2:ℝ)*((m:ℝ)*((1/2-β)*log m)) = (m:ℝ)*((1-2*β)*log m)/2^2 by ring,
          sqrt_div' _ (by norm_num),sqrt_sq (by norm_num)]
      rw [e1,e2,root_cancel (a:=1/2) (by norm_num)]
  refine ratio_congr key h8 ?_
  filter_upwards [hm0,hR.eventually (eventually_gt_atTop 1)] with m h2 h3
  exact (sqrt_pos.mpr (mul_pos (by positivity) (log_pos h3))).ne'

/-- Every fixed number of ballots beyond the first gives the same constant. -/
theorem fixed_draws {T : ℕ} (hT : 2 ≤ T) :
    Tendsto (fun m : ℕ => sampleCost m T/(√((m:ℝ)*log m)/2)) atTop (𝓝 1) := by
  have hM := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hT' : (0:ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hR : Tendsto (fun m : ℕ => √(m:ℝ)/T) atTop atTop :=
    (tendsto_sqrt_atTop.comp hM).atTop_div_const hT'
  have key := few_draws (T:=fun _ => T) (Eventually.of_forall fun _ => hT) hR
  have hm1 := hM.eventually (eventually_gt_atTop 1)
  have hlog : Tendsto (fun m : ℕ => log (√(m:ℝ)/T)/(log m/2)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun m : ℕ => log (T:ℝ)/(log m/2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_log_atTop.comp hM).atTop_div_const (by norm_num))
    have h4 := h2.const_sub 1
    rw [sub_zero] at h4
    refine h4.congr' ?_
    filter_upwards [hm1] with m hm
    have hl := log_pos hm
    rw [log_div (sqrt_pos.mpr (by linarith)).ne' hT'.ne',log_sqrt (by linarith),sub_div,
      div_self (by positivity)]
  have hm0 : ∀ᶠ m : ℕ in atTop, 0 < m := eventually_gt_atTop 0
  have h8 : Tendsto (fun m : ℕ => √((m:ℝ)/2*log (√(m:ℝ)/T))/(√((m:ℝ)*log m)/2)) atTop (𝓝 1) := by
    refine (root_congr (m:=fun m => m) hm0 ?_ hlog).congr' ?_
    · filter_upwards [hm1] with m hm
      exact div_pos (log_pos hm) (by norm_num)
    · filter_upwards with m
      have e1 : (m:ℝ)/2*log (√(m:ℝ)/T) = (1/2)*((m:ℝ)*log (√(m:ℝ)/T)) := by ring
      have e2 : √((m:ℝ)*log m)/2 = √((1/2)*((m:ℝ)*(log m/2))) := by
        rw [show (1/2:ℝ)*((m:ℝ)*(log m/2)) = (m:ℝ)*log m/2^2 by ring,
          sqrt_div' _ (by norm_num),sqrt_sq (by norm_num)]
      rw [e1,e2,root_cancel (a:=1/2) (by norm_num)]
  refine ratio_congr key h8 ?_
  filter_upwards [hm0,hR.eventually (eventually_gt_atTop 1)] with m h2 h3
  exact (sqrt_pos.mpr (mul_pos (by positivity) (log_pos h3))).ne'

/-- The second ballot lowers the guarantee by the factor 1/√2. -/
theorem second_ballot :
    Tendsto (fun m : ℕ => sampleCost m 2/sampleCost m 1) atTop (𝓝 (1/√2)) := by
  have hM := tendsto_natCast_atTop_atTop (R:=ℝ)
  have h1 := fixed_draws le_rfl
  have hm0 : ∀ᶠ m : ℕ in atTop, 0 < m := eventually_gt_atTop 0
  have h2 : Tendsto (fun m : ℕ => sampleCost m 1/√((m:ℝ)*(log m/2))) atTop (𝓝 1) :=
    (one_draw (d:=fun m => m) tendsto_id hm0).congr fun _ => rfl
  have h3 := (h1.div h2 one_ne_zero).mul_const (1/√2)
  rw [div_one,one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hM.eventually (eventually_gt_atTop 1)] with m hm
  have hl := log_pos hm
  have e1 : √((m:ℝ)*(log m/2)) = √((m:ℝ)*log m)/√2 := by
    rw [← sqrt_div' _ (by norm_num)]; ring_nf
  have h4 : 0 < √((m:ℝ)*log m) := sqrt_pos.mpr (by positivity)
  have h5 : 0 < √(2:ℝ) := sqrt_pos.mpr (by norm_num)
  have h6 := mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  simp only [Pi.div_apply]
  rw [e1]
  rcases eq_or_ne (sampleCost m 1) 0 with h0 | h0
  · simp [h0]
  · field_simp
    linear_combination -(sampleCost m 2) * h6

#print axioms JointRanks.Reading.power_draws
#print axioms JointRanks.Reading.fixed_draws
#print axioms JointRanks.Reading.second_ballot
#print axioms JointRanks.Reading.one_draw
#print axioms JointRanks.Reading.few_draws
end JointRanks.Reading
