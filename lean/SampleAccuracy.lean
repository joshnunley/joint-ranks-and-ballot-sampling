import Accuracy

/-! The table order and the number of ballots needed for a prescribed relative precision. -/
noncomputable section
namespace JointRanks.Degree
open Finset Filter Topology Real JointRanks.Reading JointRanks.Rare JointRanks.Rankings
open JointRanks.Stationary (level level_spec value_lt)

/-- Shrinking the argument of I by a factor near one costs a fixed share. -/
theorem rate_loss {ρ x : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rate x-rate (ρ*x) ≤ x^2*(rate 1-rate ρ) := by
  have key {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (hxy : x ≤ y) :
      rate x-rate (ρ*x) ≤ (x/y)^2*(rate y-rate (ρ*y)) := by
    have hy : |y| < 1 := by rwa [abs_of_pos hy0]
    have hx : |x| < 1 := by rw [abs_of_nonneg hx0]; linarith
    have hs {z : ℝ} (h0' : 0 ≤ z) (hz : z < 1) : |ρ*z| < 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left h0' h1).trans_lt hz
    have a1 := (rate_series hx).sub (rate_series (hs hx0 (by linarith)))
    have a2 := ((rate_series hy).sub (rate_series (hs hy0.le hy1))).mul_left ((x/y)^2)
    refine hasSum_le (fun k => ?_) a1 a2
    have h2 : 0 ≤ x/y := by positivity
    have h3 : x/y ≤ 1 := (div_le_one hy0).mpr hxy
    have h4 : (x/y)^(2*k+2) ≤ (x/y)^2 := pow_le_pow_of_le_one h2 h3 (by omega)
    have h5 : ρ^(2*k+2) ≤ 1 := pow_le_one₀ h0 h1
    have h6 : x^(2*k+2) = (x/y)^(2*k+2)*y^(2*k+2) := by rw [← mul_pow,div_mul_cancel₀ _ hy0.ne']
    have h7 : 0 ≤ 1/((2*(k:ℝ)+1)*(2*k+2))*(y^(2*k+2)*(1-ρ^(2*k+2))) :=
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    calc _ = (x/y)^(2*k+2)*(1/((2*(k:ℝ)+1)*(2*k+2))*(y^(2*k+2)*(1-ρ^(2*k+2)))) := by
          rw [mul_pow,h6]; ring
      _ ≤ (x/y)^2*(1/((2*(k:ℝ)+1)*(2*k+2))*(y^(2*k+2)*(1-ρ^(2*k+2)))) :=
          mul_le_mul_of_nonneg_right h4 h7
      _ = _ := by rw [mul_pow]; ring
  rcases hx1.eq_or_lt with rfl | hlt
  · simp
  have hc : ContinuousAt (fun y : ℝ => (x/y)^2*(rate y-rate (ρ*y))) 1 := by
    refine ((continuousAt_const.div continuousAt_id one_ne_zero).pow 2).mul ?_
    exact (rate_continuous.sub (rate_continuous.comp (continuous_const.mul continuous_id))).continuousAt
  have hl := hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Iio 1))
  simp only [div_one,mul_one] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [Ioo_mem_nhdsLT (show max x (1/2) < 1 from max_lt hlt (by norm_num))] with y hy
  exact key (lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hy.1.le)) hy.2
    ((le_max_left _ _).trans hy.1.le)

theorem rate_near {c : ℝ} (hc : c < 1) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ x : ℝ, 0 < x → x ≤ 1 → c*rate x < rate (ρ*x) := by
  have h1 : ∀ᶠ ρ : ℝ in 𝓝[<] 1, rate 1-(1-c)/2 < rate ρ :=
    (rate_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (by linarith)
  obtain ⟨ρ,h2,h3⟩ := (h1.and (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).exists
  refine ⟨ρ,h3.1,h3.2,fun x hx0 hx1 => ?_⟩
  have h4 := rate_loss h3.1.le h3.2.le hx0.le hx1
  have h5 := rate_lower hx0.le hx1
  have h6 : 0 < x^2 := by positivity
  nlinarith

/-- The logarithm of the number of draws over √m that corresponds to the order h. -/
def budget (d h : ℝ) : ℝ := 2*cost d (min h d)

/-- A smaller budget keeps the reach below a smaller order. -/
theorem reach_budget {c : ℝ} (hc : c < 1) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ d h x : ℝ, 0 < d → 0 < h →
    0 ≤ x → x ≤ c*budget d h → reach d x ≤ ρ*h := by
  obtain ⟨ρ,h0,h1,h2⟩ := rate_near hc
  refine ⟨ρ,h0,h1,fun d h x hd hh hx0 hx => ?_⟩
  obtain ⟨a1,a2,a3⟩ := reach_mem hd.le hx0
  have hw : 0 < min h d := lt_min hh hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (min_le_left h d) h0.le)
  by_contra hn
  push Not at hn
  have hx1 : min h d/d ≤ 1 := (div_le_one hd).mpr (min_le_right _ _)
  have b1 := h2 (min h d/d) (by positivity) hx1
  have b2 := rate_linear (x:=ρ*(min h d/d)) (y:=reach d x/d) (by positivity)
    (by rw [← mul_div_assoc]; gcongr) ((div_le_one hd).mpr a2)
  have b3 : rate (ρ*(min h d/d)) ≤ rate (reach d x/d) := by
    have h3 : 0 < reach d x/d := div_pos (lt_trans (by positivity) hn) hd
    have h4 := rate_nonneg h3.le ((div_le_one hd).mpr a2)
    refine le_of_mul_le_mul_right (b2.trans (mul_le_mul_of_nonneg_left ?_ h4)) h3
    rw [← mul_div_assoc]; gcongr
  unfold budget cost at *
  nlinarith

/-- The reach at a fixed share of the budget is not much smaller than the order. -/
theorem budget_reach {ρ d h x : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hd : 0 < d) (hh : 0 < h)
    (hx : ρ*budget d h ≤ x) : ρ*min h d ≤ reach d x := by
  have hw : 0 < min h d := lt_min hh hd
  have hx1 : min h d/d ≤ 1 := (div_le_one hd).mpr (min_le_right _ _)
  refine le_csSup allowed_bounded ⟨by positivity,
    (mul_le_of_le_one_left hw.le hρ1).trans (min_le_right _ _),le_trans ?_ hx⟩
  have h1 := rate_linear (x:=ρ*(min h d/d)) (y:=min h d/d) (by positivity)
    (mul_le_of_le_one_left (by positivity) hρ1) hx1
  have h2 : rate (ρ*(min h d/d)) ≤ ρ*rate (min h d/d) := by
    refine le_of_mul_le_mul_right ?_ (show 0 < min h d/d by positivity)
    linarith
  unfold budget cost
  rw [mul_div_assoc]
  nlinarith

theorem budget_low {d h : ℝ} (hd : 0 < d) (hh : 0 < h) : (min h d)^2/d ≤ budget d h := by
  have hw : 0 < min h d := lt_min hh hd
  have h1 := rate_lower (x:=min h d/d) (by positivity) ((div_le_one hd).mpr (min_le_right _ _))
  unfold budget cost
  calc _ = 2*(d*((min h d/d)^2/2)) := by field_simp
    _ ≤ _ := by gcongr

/-- The leading value for an order r. -/
def orderLead (m : ℕ) (r : ℝ) : ℝ := 2*√((m:ℝ)*V (log m/(8*r^2)))

/-- An order below ρ c_ε √(log m) leaves a gap that does not depend on m. -/
theorem order_far {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) (hρ1 : ρ < 1) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ∀ (m : ℕ) (r : ℝ), 0 < m → 0 < log (m:ℝ) → 0 < r → r ≤ ρ*(level ε*√(log m)) →
      (1+ε+q)*(2*√(V 0*m)) < (1-q)*orderLead m r := by
  obtain ⟨hκ,hv⟩ := level_spec hε
  have hv0 := value_pos
  have hs := sqrt_pos.mpr hv0
  have h1 : V (1/(8*(level ε)^2)) < V (1/(8*(ρ*level ε)^2)) := by
    refine value_lt (by positivity) (one_div_lt_one_div_of_lt (by positivity) ?_)
    have : ρ^2 < 1 := pow_lt_one₀ hρ.le hρ1 two_ne_zero
    rw [mul_pow]; nlinarith [pow_pos hκ 2]
  have h2 : (1+ε)*√(V 0) < √(V (1/(8*(ρ*level ε)^2))) := by
    rw [← sqrt_sq (show 0 ≤ 1+ε by linarith),mul_comm,← sqrt_mul hv0.le,← hv]
    exact sqrt_lt_sqrt (by rw [hv]; positivity) h1
  have h3 : ContinuousAt (fun q : ℝ => (1-q)*√(V (1/(8*(ρ*level ε)^2)))-(1+ε+q)*√(V 0)) 0 := by
    fun_prop
  have h4 : ∀ᶠ q : ℝ in 𝓝[>] 0,
      0 < (1-q)*√(V (1/(8*(ρ*level ε)^2)))-(1+ε+q)*√(V 0) :=
    (h3.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt
      (by simp only [sub_zero,one_mul,add_zero]; linarith)
  obtain ⟨q,h5,h6⟩ := (h4.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  refine ⟨q,h6.1,h6.2,fun m r hm hl hr hrl => ?_⟩
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h7 : 1/(8*(ρ*level ε)^2) ≤ log m/(8*r^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : r^2 ≤ (ρ*(level ε*√(log m)))^2 := by gcongr
    have h9 : (ρ*(level ε*√(log (m:ℝ))))^2 = (ρ*level ε)^2*log m := by
      rw [← mul_assoc,mul_pow,sq_sqrt hl.le]
    linarith
  have h8 : √(m:ℝ)*√(V (1/(8*(ρ*level ε)^2))) ≤ √((m:ℝ)*V (log m/(8*r^2))) := by
    rw [← sqrt_mul hm'.le]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (value_mono h7) hm'.le)
  have hR := sqrt_pos.mpr hm'
  unfold orderLead
  rw [sqrt_mul hv0.le]
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1-q by linarith [h6.2])
  nlinarith [mul_pos hR h5]

/-- An order above ρ c_ε √(log m), with ρ near one, is nearly enough. -/
theorem order_near {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    ∀ (m : ℕ) (r : ℝ), 0 < m → 0 < log (m:ℝ) → ρ*(level ε*√(log m)) ≤ r →
      (1+(1-ρ))*orderLead m r ≤ (1+ε+η)*(2*√(V 0*m)) := by
  obtain ⟨hκ,hv⟩ := level_spec hε
  have hv0 := value_pos
  have hs := sqrt_pos.mpr hv0
  have h1 : √(V (1/(8*(1*level ε)^2))) = (1+ε)*√(V 0) := by
    rw [one_mul,hv,sqrt_mul hv0.le,sqrt_sq (by linarith)]; ring
  have h2 : ContinuousAt (fun ρ : ℝ => (1+(1-ρ))*√(V (1/(8*(ρ*level ε)^2)))) 1 := by
    refine ContinuousAt.mul (by fun_prop) (ContinuousAt.sqrt ?_)
    refine value_continuous.continuousAt.comp (continuousAt_const.div (by fun_prop) ?_)
    rw [one_mul]; positivity
  have h3 : ∀ᶠ ρ : ℝ in 𝓝[<] 1, (1+(1-ρ))*√(V (1/(8*(ρ*level ε)^2))) < (1+ε+η)*√(V 0) := by
    refine (h2.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const ?_
    simp only [sub_self,add_zero]
    rw [h1,one_mul]
    nlinarith
  obtain ⟨ρ,h5,h6⟩ := (h3.and (Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num))).exists
  refine ⟨ρ,h6.1,h6.2,fun m r hm hl hrl => ?_⟩
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hρ := h6.1
  have hq : 0 < ρ*(level ε*√(log (m:ℝ))) := by have := sqrt_pos.mpr hl; positivity
  have hr : 0 < r := hq.trans_le hrl
  have h7 : log m/(8*r^2) ≤ 1/(8*(ρ*level ε)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h8 : (ρ*(level ε*√(log m)))^2 ≤ r^2 := by gcongr
    have h9 : (ρ*(level ε*√(log (m:ℝ))))^2 = (ρ*level ε)^2*log m := by
      rw [← mul_assoc,mul_pow,sq_sqrt hl.le]
    linarith
  have h8 : √((m:ℝ)*V (log m/(8*r^2))) ≤ √(m:ℝ)*√(V (1/(8*(ρ*level ε)^2))) := by
    rw [← sqrt_mul hm'.le]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (value_mono h7) hm'.le)
  have hR := sqrt_pos.mpr hm'
  unfold orderLead
  rw [sqrt_mul hv0.le]
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 1+(1-ρ) by linarith [h6.2])
  nlinarith [mul_pos hR (sub_pos.mpr h5)]

variable {ι : Type} {l : Filter ι} {m T d : ι → ℕ}

/-- The limiting upper ratio to 2√(Cm) is at most 1+ε. -/
def Within (l : Filter ι) (m : ι → ℕ) (S : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ i in l, S i ≤ (1+ε+η)*(2*√(V 0*m i))

/-- The lower limit of d/(c_ε √(log m)) is at least one. -/
def Deep (l : Filter ι) (m d : ι → ℕ) (ε : ℝ) : Prop :=
  ∀ c : ℝ, c < 1 → ∀ᶠ i in l, c*(level ε*√(log (m i:ℝ))) ≤ d i

theorem log_top (hm : Tendsto m l atTop) : Tendsto (fun i => log (m i:ℝ)) l atTop :=
  tendsto_log_atTop.comp (real_top hm)

theorem deep_needed (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i) (hdm : ∀ᶠ i in l, d i ≤ m i)
    {ε : ℝ} (hε : 0 < ε) {S : ι → ℝ} (hS : ∀ᶠ i in l, tableCost (m i) (d i) ≤ S i)
    (h : Within l m S ε) : Deep l m d ε := by
  intro c hc
  obtain ⟨hκ,_⟩ := level_spec hε
  obtain ⟨q,hq0,hq1,hq⟩ := order_far (ρ:=max c (1/2)) hε (by positivity) (max_lt hc (by norm_num))
  filter_upwards [(table_limit hm hd hdm).eventually_const_lt (show 1-q < 1 by linarith),
    h q hq0,hS,hm.eventually_gt_atTop 0,hd,(log_top hm).eventually_gt_atTop 0]
    with i a1 a2 a3 a4 a5 a6
  by_contra hn
  push Not at hn
  have hr := sqrt_pos.mpr a6
  have b1 := hq (m i) (d i) a4 a6 (Nat.cast_pos.mpr a5) (hn.le.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  rw [lt_div_iff₀ (tableLead_pos a4)] at a1
  have b2 : orderLead (m i) (d i) = tableLead (m i) (d i) := rfl
  rw [b2] at b1
  linarith

/-- The table order needed for a prescribed precision. -/
theorem table_precision (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hdm : ∀ᶠ i in l, d i ≤ m i) {ε : ℝ} (hε : 0 < ε) :
    Within l m (fun i => tableCost (m i) (d i)) ε ↔ Deep l m d ε := by
  refine ⟨deep_needed hm hd hdm hε (.of_forall fun _ => le_rfl),fun h η hη => ?_⟩
  obtain ⟨ρ,h0,h1,h2⟩ := order_near hε hη
  filter_upwards [(table_limit hm hd hdm).eventually_lt_const (show 1 < 1+(1-ρ) by linarith),
    h ρ h1,hm.eventually_gt_atTop 0,(log_top hm).eventually_gt_atTop 0] with i a1 a2 a3 a4
  rw [div_lt_iff₀ (tableLead_pos a3)] at a1
  exact a1.le.trans (h2 (m i) (d i) a3 a4 a2)

/-- The lower limit of log(T/√m)/b is at least one. -/
def Plenty (l : Filter ι) (m T d : ι → ℕ) (ε : ℝ) : Prop :=
  ∀ c : ℝ, c < 1 → ∀ᶠ i in l, c*budget (d i) (level ε*√(log (m i:ℝ))) ≤ log (T i/√(m i:ℝ))

/-- The budget is much larger than log log m. -/
theorem budget_large (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hdo : Tendsto (fun i => (d i:ℝ)*log (log (m i))/log (m i)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε)
    (h : Deep l m d ε) :
    Tendsto (fun i => budget (d i) (level ε*√(log (m i:ℝ)))/log (log (m i))) l atTop := by
  obtain ⟨hκ,_⟩ := level_spec hε
  have hL := log_top hm
  have hLL : Tendsto (fun i => log (log (m i:ℝ))) l atTop := tendsto_log_atTop.comp hL
  refine tendsto_atTop.mpr fun M => ?_
  have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
  filter_upwards [h (1/2) (by norm_num),hd,hL.eventually_gt_atTop 0,hLL.eventually_gt_atTop 0,
    hdo.eventually_lt_const (show 0 < (level ε)^2/(4*max M 1) by positivity)] with i a1 a2 a3 a4 a5
  have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr a2
  have hr := sqrt_pos.mpr a3
  have hh : 0 < level ε*√(log (m i:ℝ)) := by positivity
  have b1 := budget_low hd' hh
  have b2 : 1/2*(level ε*√(log (m i:ℝ))) ≤ min (level ε*√(log (m i:ℝ))) (d i) :=
    le_min (by linarith) a1
  have b3 : (level ε)^2*log (m i)/4 ≤ (min (level ε*√(log (m i:ℝ))) (d i))^2 := by
    calc _ = (1/2*(level ε*√(log (m i:ℝ))))^2 := by rw [mul_pow,mul_pow,sq_sqrt a3.le]; ring
      _ ≤ _ := by gcongr
  rw [div_lt_div_iff₀ a3 (by positivity)] at a5
  refine (le_max_left M 1).trans ?_
  rw [le_div_iff₀ a4]
  refine le_trans ?_ b1
  rw [le_div_iff₀ hd']
  linarith

/-- The corollary on the sample size for a prescribed precision. -/
theorem sample_precision (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hT : ∀ᶠ i in l, 0 < T i)
    (hdo : Tendsto (fun i => (d i:ℝ)*log (log (m i))/log (m i)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Within l m (fun i => drawCost (m i) (T i) (d i)) ε ↔ Deep l m d ε ∧ Plenty l m T d ε := by
  obtain ⟨hκ,_⟩ := level_spec hε
  have hL := log_top hm
  have hLL : Tendsto (fun i => log (log (m i:ℝ))) l atTop := tendsto_log_atTop.comp hL
  have hm0 := hm.eventually_gt_atTop 0
  have hdm : ∀ᶠ i in l, d i ≤ m i := by
    filter_upwards [hdo.eventually_lt_const one_pos,hL.eventually_gt_atTop 0,
      hLL.eventually_ge_atTop 1,hm0] with i a1 a2 a3 a4
    rw [div_lt_one a2] at a1
    have h1 : (d i:ℝ) ≤ d i*log (log (m i)) := le_mul_of_one_le_right (Nat.cast_nonneg _) a3
    have h2 := log_le_sub_one_of_pos (show (0:ℝ) < m i from Nat.cast_pos.mpr a4)
    have h3 : (d i:ℝ) ≤ m i := by linarith
    exact_mod_cast h3
  constructor
  · intro h
    have hD : Deep l m d ε := by
      refine deep_needed hm hd hdm hε ?_ h
      filter_upwards [hm0,hdm] with i a1 a2
      exact table_draws a1 a2 (T i)
    refine ⟨hD,fun c hc => ?_⟩
    have hB := budget_large hm hd hdo hε hD
    set c₁ := max c (1/2) with hc₁
    have hc1 : c₁ < 1 := max_lt hc (by norm_num)
    have hc0 : 1/2 ≤ c₁ := le_max_right _ _
    obtain ⟨c₂,h12,h2⟩ := exists_between hc1
    obtain ⟨ρ,hρ0,hρ1,hρ⟩ := reach_budget h2
    obtain ⟨q,hq0,hq1,hq⟩ := order_far hε hρ0 hρ1
    set b : ι → ℝ := fun i => budget (d i) (level ε*√(log (m i:ℝ))) with hb
    have hbt : Tendsto b l atTop := by
      refine tendsto_atTop_mono' l ?_ hB
      filter_upwards [hLL.eventually_ge_atTop 1,hB.eventually_ge_atTop 0] with i a1 a2
      have h3 : b i = b i/log (log (m i))*log (log (m i)) := by
        rw [div_mul_cancel₀]; linarith
      rw [h3]
      exact le_mul_of_one_le_right a2 a1
    set T' : ι → ℕ := fun i => ⌈√(m i:ℝ)*exp (c₁*b i)⌉₊ with hT'
    have hlow : ∀ᶠ i in l, 0 < T' i ∧ c₁*b i ≤ log (T' i/√(m i:ℝ)) ∧
        log (T' i/√(m i:ℝ)) ≤ c₂*b i := by
      filter_upwards [hm0,hbt.eventually_ge_atTop (log 2/(c₂-c₁)),hbt.eventually_ge_atTop 0]
        with i a1 a2 a3
      have hm1 : (1:ℝ) ≤ m i := by exact_mod_cast a1
      have hR : 1 ≤ √(m i:ℝ) := one_le_sqrt.mpr hm1
      have hR0 : 0 < √(m i:ℝ) := by linarith
      have hx : 0 < √(m i:ℝ)*exp (c₁*b i) := by positivity
      have h3 : 0 < T' i := Nat.ceil_pos.mpr hx
      have h4 := Nat.le_ceil (√(m i:ℝ)*exp (c₁*b i))
      have h5 := (Nat.ceil_lt_add_one hx.le).le
      have h6 : 1 ≤ exp (c₁*b i) := one_le_exp (by positivity)
      refine ⟨h3,?_,?_⟩
      · rw [le_log_iff_exp_le (div_pos (Nat.cast_pos.mpr h3) hR0),le_div_iff₀ hR0,mul_comm]
        exact h4
      · rw [log_le_iff_le_exp (div_pos (Nat.cast_pos.mpr h3) hR0),div_le_iff₀ hR0]
        have h7 : 2*exp (c₁*b i) ≤ exp (c₂*b i) := by
          rw [div_le_iff₀ (by linarith)] at a2
          calc _ = exp (log 2+c₁*b i) := by rw [exp_add,exp_log two_pos]
            _ ≤ _ := exp_le_exp.mpr (by linarith)
        have h8 : 1 ≤ √(m i:ℝ)*exp (c₁*b i) := one_le_mul_of_one_le_of_one_le hR h6
        calc (T' i:ℝ) ≤ √(m i:ℝ)*(2*exp (c₁*b i)) := by linarith
          _ ≤ √(m i:ℝ)*exp (c₂*b i) := by gcongr
          _ = _ := mul_comm _ _
    have ha : Tendsto (fun i => log (T' i/√(m i:ℝ))/log (log (m i))) l atTop := by
      refine tendsto_atTop_mono' l ?_ (hB.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num))
      filter_upwards [hlow,hLL.eventually_gt_atTop 0,hbt.eventually_ge_atTop 0] with i a1 a2 a3
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right (le_trans ?_ a1.2.1) a2.le
      exact mul_le_mul_of_nonneg_right hc0 a3
    filter_upwards [(many_draws hm hd (hlow.mono fun _ h => h.1) ha).eventually_const_lt
      (show 1-q < 1 by linarith),h q hq0,hlow,hm0,hd,hL.eventually_gt_atTop 0,hT,
      hbt.eventually_gt_atTop 0] with i a1 a2 a3 a4 a5 a6 a7 a8
    by_contra hn
    push Not at hn
    have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr a5
    have hR : 0 < √(m i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr a4)
    have hh : 0 < level ε*√(log (m i:ℝ)) := by have := sqrt_pos.mpr a6; positivity
    have b1 : T i ≤ T' i := by
      have h3 : log (T i/√(m i:ℝ)) ≤ c₁*b i :=
        hn.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) a8.le)
      rw [log_le_iff_le_exp (div_pos (Nat.cast_pos.mpr a7) hR),div_le_iff₀ hR,mul_comm] at h3
      exact_mod_cast h3.trans (Nat.le_ceil _)
    have b2 : drawCost (m i) (T' i) (d i) ≤ drawCost (m i) (T i) (d i) := drawCost_antitone a4 b1
    have hx0 : 0 < log (T' i/√(m i:ℝ)) := lt_of_lt_of_le (by positivity) a3.2.1
    have b3 := hρ (d i) (level ε*√(log (m i:ℝ))) _ hd' hh hx0.le a3.2.2
    have b4 : 0 < reach (d i) (log (T' i/√(m i:ℝ))) := by
      have h3 := reach_low hd' hx0.le
      have h4 : 0 < min ((d i:ℝ)^2) (d i*log (T' i/√(m i:ℝ))/2) := by positivity
      have h5 := reach_nonneg hd'.le hx0.le
      rcases h5.eq_or_lt with h6 | h6
      · rw [← h6,zero_pow two_ne_zero] at h3; exact absurd h3 (not_le.mpr h4)
      · exact h6
    have b5 := hq (m i) _ a4 a6 b4 b3
    rw [lt_div_iff₀ (leading_pos a4 _)] at a1
    have b6 : orderLead (m i) (reach (d i) (log (T' i/√(m i:ℝ)))) =
        leading (m i) (d i) (log (T' i/√(m i:ℝ))) := rfl
    rw [b6] at b5
    linarith
  · rintro ⟨hD,hP⟩ η hη
    obtain ⟨ρ,h0,h1,h2⟩ := order_near hε hη
    have hB := budget_large hm hd hdo hε hD
    have hr1 : √ρ < 1 := (sqrt_lt' one_pos).mpr (by rwa [one_pow])
    have hr0 : 0 < √ρ := sqrt_pos.mpr h0
    have ha : Tendsto (fun i => log (T i/√(m i:ℝ))/log (log (m i))) l atTop := by
      refine tendsto_atTop_mono' l ?_ (hB.const_mul_atTop (show (0:ℝ) < 1/2 by norm_num))
      filter_upwards [hP (1/2) (by norm_num),hLL.eventually_gt_atTop 0] with i a1 a2
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right a1 a2.le
    filter_upwards [(many_draws hm hd hT ha).eventually_lt_const (show 1 < 1+(1-ρ) by linarith),
      hD (√ρ) hr1,hP (√ρ) hr1,hm0,hd,hL.eventually_gt_atTop 0] with i a1 a2 a3 a4 a5 a6
    have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr a5
    have hh : 0 < level ε*√(log (m i:ℝ)) := by have := sqrt_pos.mpr a6; positivity
    have b1 := budget_reach hr0 hr1.le hd' hh a3
    have b2 : √ρ*(level ε*√(log (m i:ℝ))) ≤ min (level ε*√(log (m i:ℝ))) (d i) :=
      le_min (mul_le_of_le_one_left hh.le hr1.le) a2
    have b3 : ρ*(level ε*√(log (m i:ℝ))) ≤ reach (d i) (log (T i/√(m i:ℝ))) := by
      refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left b2 hr0.le).trans b1)
      rw [← mul_assoc (√ρ) (√ρ),mul_self_sqrt h0.le]
    rw [div_lt_iff₀ (leading_pos a4 _)] at a1
    exact a1.le.trans (h2 (m i) _ a4 a6 b3)

theorem rate_geometric {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : rate x ≤ x^2/2*(1-x^2)⁻¹ := by
  have h2 : x^2 < 1 := pow_lt_one₀ h0 h1 two_ne_zero
  have s1 := rate_series (abs_lt.mpr ⟨by linarith,h1⟩)
  have s2 := (hasSum_geometric_of_lt_one (sq_nonneg x) h2).mul_left (x^2/2)
  refine hasSum_le (fun k => ?_) s1 s2
  have h3 : 1/((2*(k:ℝ)+1)*(2*k+2)) ≤ 1/2 := by
    refine one_div_le_one_div_of_le two_pos ?_
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  calc _ ≤ 1/2*x^(2*k+2) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by rw [← pow_mul]; ring

/-- I(x) ~ x²/2 at zero. -/
theorem rate_zero_limit : Tendsto (fun x : ℝ => 2*rate x/x^2) (𝓝[>] 0) (𝓝 1) := by
  have h : ContinuousAt (fun x : ℝ => (1-x^2)⁻¹) 0 :=
    ContinuousAt.inv₀ (by fun_prop) (by norm_num)
  have h1 := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  rw [zero_pow two_ne_zero,sub_zero,inv_one] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_ <;>
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
  · rw [le_div_iff₀ (pow_pos hx.1 2)]
    linarith [rate_lower hx.1.le hx.2.le]
  · rw [div_le_iff₀ (pow_pos hx.1 2)]
    linarith [rate_geometric hx.1.le hx.2]

/-- For table orders far above √(log m) the budget is c_ε² log m / d to leading order. -/
theorem budget_middle (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hdl : Tendsto (fun i => (d i:ℝ)/√(log (m i:ℝ))) l atTop) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => budget (d i) (level ε*√(log (m i:ℝ)))/(log (m i)/d i)) l
      (𝓝 ((level ε)^2)) := by
  obtain ⟨hκ,_⟩ := level_spec hε
  have hx : Tendsto (fun i => level ε*√(log (m i:ℝ))/d i) l (𝓝 0) := by
    have h := (tendsto_const_nhds (x:=level ε)).div_atTop hdl
    refine h.congr fun i => ?_
    rw [div_div_eq_mul_div]
  have hx' : Tendsto (fun i => level ε*√(log (m i:ℝ))/d i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx,?_⟩
    filter_upwards [hd,(log_top hm).eventually_gt_atTop 0] with i a1 a2
    have := sqrt_pos.mpr a2
    have : (0:ℝ) < d i := Nat.cast_pos.mpr a1
    exact Set.mem_Ioi.mpr (by positivity)
  have h := (rate_zero_limit.comp hx').mul_const ((level ε)^2)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hd,(log_top hm).eventually_gt_atTop 0,hx.eventually_lt_const one_pos]
    with i a1 a2 a3
  have hr := sqrt_pos.mpr a2
  have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr a1
  have hs := sq_sqrt a2.le
  rw [div_lt_one hd'] at a3
  simp only [Function.comp_apply]
  unfold budget cost
  rw [min_eq_left a3.le]
  generalize rate (level ε*√(log (m i:ℝ))/d i) = y
  rw [div_pow,mul_pow,hs]
  field_simp

/-- The worked example after the corollary: for √(log m) ≪ d ≪ log m / log log m, the
condition is a lower limit of at least c_ε² for d log(T/√m)/log m. -/
theorem sample_middle (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hT : ∀ᶠ i in l, 0 < T i) (hdl : Tendsto (fun i => (d i:ℝ)/√(log (m i:ℝ))) l atTop)
    (hdo : Tendsto (fun i => (d i:ℝ)*log (log (m i))/log (m i)) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Within l m (fun i => drawCost (m i) (T i) (d i)) ε ↔
      ∀ c : ℝ, c < (level ε)^2 → ∀ᶠ i in l, c ≤ log (T i/√(m i:ℝ))*d i/log (m i) := by
  obtain ⟨hκ,_⟩ := level_spec hε
  have hκ2 : 0 < (level ε)^2 := by positivity
  have hL := log_top hm
  have hD : Deep l m d ε := by
    intro c hc
    filter_upwards [hdl.eventually_ge_atTop (max c 0*level ε),hL.eventually_gt_atTop 0] with i a1 a2
    have hr := sqrt_pos.mpr a2
    rw [le_div_iff₀ hr] at a1
    refine le_trans ?_ a1
    rw [← mul_assoc]
    gcongr; exact le_max_left _ _
  have hB := budget_middle hm hd hdl hε
  have hpos : ∀ᶠ i in l, 0 ≤ budget (d i) (level ε*√(log (m i:ℝ))) := by
    filter_upwards [hd,hL.eventually_gt_atTop 0] with i a1 a2
    have hr := sqrt_pos.mpr a2
    exact le_trans (by positivity) (budget_low (Nat.cast_pos.mpr a1) (by positivity))
  rw [sample_precision hm hd hT hdo hε,and_iff_right hD]
  constructor
  · intro h c hc
    obtain ⟨c₁,b1,b2⟩ := exists_between (show max (c/(level ε)^2) 0 < 1 from
      max_lt ((div_lt_one hκ2).mpr hc) one_pos)
    have hc1 : 0 < c₁ := (le_max_right _ _).trans_lt b1
    have hc2 : c/c₁ < (level ε)^2 := by
      have := (le_max_left _ _).trans_lt b1
      rw [div_lt_iff₀ hκ2] at this
      rw [div_lt_iff₀ hc1]; linarith
    filter_upwards [h c₁ b2,hB.eventually_const_lt hc2,hd,hL.eventually_gt_atTop 0] with i a1 a2 a3 a4
    have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr a3
    have hq : 0 < log (m i:ℝ)/d i := by positivity
    rw [div_lt_div_iff₀ hc1 hq] at a2
    rw [le_div_iff₀ a4]
    have h3 : c*(log (m i:ℝ)/d i) ≤ log (T i/√(m i:ℝ)) := by linarith
    have h4 := mul_le_mul_of_nonneg_right h3 hd'.le
    rwa [mul_assoc,div_mul_cancel₀ _ hd'.ne'] at h4
  · intro h c hc
    set c₁ := max c (1/2) with hc₁
    have hc1 : c₁ < 1 := max_lt hc (by norm_num)
    have hc0 : 0 < c₁ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    obtain ⟨K,b1,b2⟩ := exists_between (show (level ε)^2 < (level ε)^2/c₁ by
      rw [lt_div_iff₀ hc0]; nlinarith)
    rw [lt_div_iff₀ hc0] at b2
    filter_upwards [h (K*c₁) b2,hB.eventually_lt_const b1,hd,hL.eventually_gt_atTop 0,hpos]
      with i a1 a2 a3 a4 a5
    have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr a3
    have hq : 0 < log (m i:ℝ)/d i := by positivity
    rw [div_lt_iff₀ hq] at a2
    rw [le_div_iff₀ a4] at a1
    have h3 : K*c₁*(log (m i:ℝ)/d i) ≤ log (T i/√(m i:ℝ)) := by
      rw [← mul_div_assoc,div_le_iff₀ hd']; exact a1
    calc _ ≤ c₁*budget (d i) (level ε*√(log (m i:ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) a5
      _ ≤ c₁*(K*(log (m i:ℝ)/d i)) := mul_le_mul_of_nonneg_left a2.le hc0.le
      _ = K*c₁*(log (m i:ℝ)/d i) := by ring
      _ ≤ _ := h3

#print axioms JointRanks.Degree.table_precision
#print axioms JointRanks.Degree.sample_precision
#print axioms JointRanks.Degree.sample_middle
end JointRanks.Degree
