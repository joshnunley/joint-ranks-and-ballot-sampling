import SharpLower
import FullDraws

/-! The limit statements of Theorem 5: the two expressions differ by a factor of at most √2,
the sharp equivalent for many draws, and the threshold for matching the tables. -/
noncomputable section
namespace JointRanks.Degree
open Finset Filter Topology Real JointRanks.Reading JointRanks.Rare JointRanks.Rankings JointRanks.Hide

/-- The reach changes by at most the root of the factor. -/
theorem reach_scale {d x c : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    √c*reach d x ≤ reach d (c*x) := by
  obtain ⟨h0,h1,h2⟩ := reach_mem hd.le hx
  set v := reach d x
  have hs : √c ≤ 1 := sqrt_le_one.mpr hc1
  have hs0 : 0 ≤ √c := sqrt_nonneg c
  refine le_csSup allowed_bounded ⟨mul_nonneg hs0 h0,(mul_le_of_le_one_left h0 hs).trans h1,?_⟩
  rcases h0.eq_or_lt with h | h
  · rw [← h,mul_zero,cost_zero,mul_zero]; positivity
  have ht : 0 < v/d := div_pos h hd
  have h3 := rate_square (x:=√c*(v/d)) (y:=v/d) (by positivity) (mul_le_of_le_one_left ht.le hs)
    ((div_le_one hd).mpr h1)
  have h4 : rate (√c*(v/d)) ≤ c*rate (v/d) := by
    refine le_of_mul_le_mul_right ?_ (pow_pos ht 2)
    refine h3.trans (le_of_eq ?_)
    rw [mul_pow,sq_sqrt hc0.le]; ring
  unfold cost at h2 ⊢
  rw [mul_div_assoc]
  calc _ ≤ 2*(d*(c*rate (v/d))) := by gcongr
    _ = c*(2*(d*rate (v/d))) := by ring
    _ ≤ _ := by gcongr

/-- V lies below its chords from zero. -/
theorem value_chord {t L : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : V (t*L) ≤ (1-t)*V 0+t*V L := by
  refine csSup_le ⟨_,contains (t*L) 1⟩ ?_
  rintro _ ⟨xs,ha,rfl⟩
  have a1 : score 0 1 1 xs ≤ V 0 := le_csSup (attainable_bounded 0) ⟨xs,ha,rfl⟩
  have a2 : score L 1 1 xs ≤ V L := le_csSup (attainable_bounded L) ⟨xs,ha,rfl⟩
  have e1 := score_change 0 (t*L) xs 1 1
  have e2 := score_change 0 L xs 1 1
  calc _ = (1-t)*score 0 1 1 xs+t*score L 1 1 xs := by rw [e1,e2]; ring
    _ ≤ _ := by gcongr

theorem leading_pos {m d : ℕ} (hm : 0 < m) (x : ℝ) : 0 < leading m d x := by
  refine lt_of_lt_of_le ?_ leading_low
  have := value_pos
  have : (0:ℝ) < m := Nat.cast_pos.mpr hm
  positivity

theorem leading_antitone {m d : ℕ} {x y : ℝ} (hd : 0 < d) (hx : 0 < x) (h : x ≤ y) :
    leading m d y ≤ leading m d x := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h1 := reach_mono (d:=d) hd'.le hx.le h
  have h2 := reach_pos hd' hx
  have h3 := log_natCast_nonneg m
  unfold leading
  gcongr
  refine value_mono ?_
  gcongr

theorem leading_scale {m d : ℕ} {x c : ℝ} (hd : 0 < d) (hx : 0 < x) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    √c*leading m d (c*x) ≤ leading m d x := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h1 := reach_scale hd' hx.le hc0 hc1
  have h2 := reach_pos hd' hx
  have h3 := log_natCast_nonneg m
  have hs : 0 < √c := sqrt_pos.mpr hc0
  have h4 : log m/(8*reach d (c*x)^2) ≤ 1/c*(log m/(8*reach d x^2)) := by
    calc _ ≤ log m/(8*(√c*reach d x)^2) := by gcongr
      _ = _ := by rw [mul_pow,sq_sqrt hc0.le]; field_simp
  have h5 : V (log m/(8*reach d (c*x)^2)) ≤ 1/c*V (log m/(8*reach d x^2)) :=
    (value_mono h4).trans (value_scale ((one_le_div hc0).mpr hc1))
  unfold leading
  calc _ = 2*√(c*(m*V (log m/(8*reach d (c*x)^2)))) := by rw [sqrt_mul hc0.le]; ring
    _ ≤ 2*√(m*V (log m/(8*reach d x^2))) := by
      refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) two_pos.le
      calc c*(m*V (log m/(8*reach d (c*x)^2))) ≤ c*(m*(1/c*V (log m/(8*reach d x^2)))) := by gcongr
        _ = _ := by field_simp

/-- The two expressions in Theorem 5 differ by a factor of at most √2. -/
theorem leading_two {m d : ℕ} {A : ℝ} (hd : 0 < d) (hA : 0 < A) (hl : 0 ≤ log (log (m:ℝ))) :
    leading m d A ≤ √2*leading m d (A+min A (log (log m))) := by
  have h1 : leading m d (2*A) ≤ leading m d (A+min A (log (log m))) :=
    leading_antitone hd (by have := le_min hA.le hl; linarith) (by linarith [min_le_left A (log (log (m:ℝ)))])
  have h2 := leading_scale (m:=m) (x:=2*A) (c:=1/2) hd (by linarith) (by norm_num) (by norm_num)
  rw [show 1/2*(2*A) = A by ring] at h2
  have h3 : √(2:ℝ)*√(1/2) = 1 := by rw [← sqrt_mul (by norm_num)]; norm_num
  calc _ = √2*(√(1/2)*leading m d A) := by rw [← mul_assoc,h3,one_mul]
    _ ≤ √2*leading m d (2*A) := by gcongr
    _ ≤ _ := by gcongr

/-- The excess differs little from the logarithm of the number of draws over √m. -/
theorem excess_range {m T d : ℕ} (hm : 0 < m) (hd : 0 < d) (hT : 0 < T) (hl : 1 ≤ log (m:ℝ)) :
    log (T/√(m:ℝ))-log (log m) ≤ excess m T d ∧ excess m T d ≤ log (T/√(m:ℝ)) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hT' : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hR : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hb : 0 < base m d := base_pos hm
  have hb1 : √(m:ℝ) ≤ base m d := le_max_right _ _
  have hb2 : base m d ≤ √(m:ℝ)*log m := by
    refine max_le ?_ (le_mul_of_one_le_right hR.le hl)
    unfold turning
    rw [sqrt_mul hm'.le]
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    refine (sqrt_le_sqrt (div_le_self (by linarith) hd1)).trans ?_
    exact sqrt_le_iff.mpr ⟨by linarith,le_self_pow₀ hl (by norm_num)⟩
  unfold excess
  rw [log_div hT'.ne' hR.ne',log_div hT'.ne' hb.ne']
  have h1 := log_le_log hR hb1
  have h2 := log_le_log hb hb2
  rw [log_mul hR.ne' (by linarith)] at h2
  exact ⟨by linarith,by linarith⟩

variable {ι : Type} {l : Filter ι} {m T d : ι → ℕ}

/-- Theorem 5, the equivalent when log(T/√m) is much larger than log log m. -/
theorem many_draws_any (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i) (hT : ∀ᶠ i in l, 0 < T i)
    (ha : Tendsto (fun i => log (T i/√(m i:ℝ))/log (log (m i))) l atTop)
    {S : ι → ℝ}
    (hS : ∀ᶠ i in l, drawCost (m i) (T i) (d i) ≤ S i ∧ S i ≤ earlyDraw (m i) (T i) (d i)) :
    Tendsto (fun i => S i/leading (m i) (d i) (log (T i/√(m i:ℝ)))) l (𝓝 1) := by
  have hL : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp (real_top hm)
  have hLL : Tendsto (fun i => log (log (m i:ℝ))) l atTop := tendsto_log_atTop.comp hL
  have hm0 := hm.eventually_gt_atTop 0
  have hE (A₀ : ℝ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) : ∀ᶠ i in l,
      0 < log (T i/√(m i:ℝ)) ∧ A₀ ≤ excess (m i) (T i) (d i) ∧
      (1-η)*log (T i/√(m i:ℝ)) ≤ excess (m i) (T i) (d i) ∧
      excess (m i) (T i) (d i) ≤ log (T i/√(m i:ℝ)) ∧
      log (log (m i:ℝ)) ≤ η*log (T i/√(m i:ℝ)) := by
    filter_upwards [hm0,hd,hT,hL.eventually_ge_atTop 1,hLL.eventually_ge_atTop (max 1 A₀),
      ha.eventually_ge_atTop (1/η)] with i a1 a2 a3 a4 a5 a6
    have h0 : 0 < log (log (m i:ℝ)) := lt_of_lt_of_le one_pos ((le_max_left _ _).trans a5)
    rw [le_div_iff₀ h0,div_mul_eq_mul_div,one_mul,div_le_iff₀ hη] at a6
    obtain ⟨b1,b2⟩ := excess_range a1 a2 a3 a4
    have h1 : 0 < log (T i/√(m i:ℝ)) := by nlinarith
    refine ⟨h1,?_,by linarith,b2,by linarith⟩
    have : η*log (T i/√(m i:ℝ)) ≤ 1/2*log (T i/√(m i:ℝ)) := by gcongr
    linarith [le_max_right 1 A₀]
  refine ratio_one (hm0.mono fun i h => leading_pos h _) (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨ε,hε,hε1,hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ c ≤ (1-ε)*√(1/(1+ε)) := by
      have h1 : ContinuousAt (fun ε : ℝ => (1-ε)*√(1/(1+ε))) 0 := by
        refine (continuousAt_const.sub continuousAt_id).mul (ContinuousAt.sqrt ?_)
        exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
      have h2 := h1.eventually_const_lt (u:=c) (by norm_num; exact hc)
      obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h2
      refine ⟨min (δ/2) (1/2),by positivity,(min_le_right _ _).trans_lt (by norm_num),(hb ?_).le⟩
      rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨A₀,hA⟩ := sharp_lower hε hε1
    filter_upwards [hm.eventually hA,hd,hT,hm0,hE (max 1 A₀) (η:=min ε (1/2)) (by positivity)
      (min_le_right _ _),hLL.eventually_ge_atTop 0,hS] with i a1 a2 a3 a4 ⟨b1,b2,b3,b4,b5⟩ a6 a7
    set a := log (T i/√(m i:ℝ)) with had
    set A := excess (m i) (T i) (d i) with hAd
    have hA1 : 1 ≤ A := (le_max_left _ _).trans b2
    have h1 := a1 (T i) (d i) a2 a3 ((le_max_right _ _).trans b2)
    have h2 : A+min A (log (log (m i))) ≤ (1+ε)*a := by
      have : min ε (1/2)*a ≤ ε*a := by gcongr; exact min_le_left _ _
      linarith [min_le_right A (log (log (m i:ℝ)))]
    have h3 : leading (m i) (d i) ((1+ε)*a) ≤ leading (m i) (d i) (A+min A (log (log (m i)))) :=
      leading_antitone a2 (by have := le_min (by linarith : 0 ≤ A) a6; linarith) h2
    have h4 := leading_scale (m:=m i) (x:=(1+ε)*a) (c:=1/(1+ε)) a2 (by positivity) (by positivity)
      ((div_le_one (by linarith)).mpr (by linarith))
    rw [← mul_assoc,one_div_mul_cancel (by linarith : (1+ε) ≠ 0),one_mul] at h4
    have h0 := (leading_pos (d:=d i) a4 a).le
    calc c*leading (m i) (d i) a ≤ (1-ε)*√(1/(1+ε))*leading (m i) (d i) a := by gcongr
      _ = (1-ε)*(√(1/(1+ε))*leading (m i) (d i) a) := by ring
      _ ≤ (1-ε)*leading (m i) (d i) ((1+ε)*a) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ ≤ _ := ((mul_le_mul_of_nonneg_left h3 (by linarith)).trans h1).trans a7.1
  · obtain ⟨ε,hε,hε1,hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ (1+ε)*(√(1-ε))⁻¹ ≤ c := by
      have h1 : ContinuousAt (fun ε : ℝ => (1+ε)*(√(1-ε))⁻¹) 0 := by
        refine (continuousAt_const.add continuousAt_id).mul (ContinuousAt.inv₀ ?_ (by norm_num))
        exact (continuousAt_const.sub continuousAt_id).sqrt
      have h2 := h1.eventually_lt_const (u:=c) (by norm_num; exact hc)
      obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h2
      refine ⟨min (δ/2) (1/2),by positivity,min_le_right _ _,(hb ?_).le⟩
      rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
      exact (min_le_left _ _).trans_lt (by linarith)
    obtain ⟨A₀,hA⟩ := short_upper hε (by linarith)
    filter_upwards [hm.eventually hA,hd,hT,hm0,hE A₀ hε hε1,hS] with i a1 a2 a3 a4 ⟨b1,b2,b3,b4,b5⟩ a7
    set a := log (T i/√(m i:ℝ)) with had
    have hs : 0 < √(1-ε) := sqrt_pos.mpr (by linarith)
    have h1 := a7.2.trans (a1 (T i) (d i) a2 a3 b2)
    have h2 := leading_antitone (m:=m i) a2 (mul_pos (by linarith) b1) b3
    have h3 := leading_scale (m:=m i) a2 b1 (c:=1-ε) (by linarith) (by linarith)
    rw [← le_inv_mul_iff₀ hs] at h3
    have h0 := (leading_pos (d:=d i) a4 a).le
    calc _ ≤ _ := h1
      _ ≤ (1+ε)*((√(1-ε))⁻¹*leading (m i) (d i) a) := by gcongr; exact h2.trans h3
      _ = (1+ε)*(√(1-ε))⁻¹*leading (m i) (d i) a := by ring
      _ ≤ _ := by gcongr

theorem many_draws (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i) (hT : ∀ᶠ i in l, 0 < T i)
    (ha : Tendsto (fun i => log (T i/√(m i:ℝ))/log (log (m i))) l atTop) :
    Tendsto (fun i => drawCost (m i) (T i) (d i)/leading (m i) (d i) (log (T i/√(m i:ℝ)))) l (𝓝 1) :=
  many_draws_any hm hd hT ha ((hm.eventually_gt_atTop 0).mono fun _ h => ⟨le_rfl,draw_early h⟩)

/-- The value of the tables of order d, in the form of Theorem 1. -/
def tableLead (m d : ℕ) : ℝ := 2*√((m:ℝ)*V (log m/(8*(d:ℝ)^2)))

theorem tableLead_pos {m d : ℕ} (hm : 0 < m) : 0 < tableLead m d := by
  have h0 := log_natCast_nonneg m
  have h1 := value_lower (show 0 ≤ log (m:ℝ)/(8*(d:ℝ)^2) by positivity)
  have : (0:ℝ) < m := Nat.cast_pos.mpr hm
  unfold tableLead
  have : 0 < V (log (m:ℝ)/(8*(d:ℝ)^2)) := by linarith
  positivity

theorem reach_four {d : ℝ} (hd : 0 < d) : reach d (log 4*d) = d := by
  have h4 : 0 < log 4 := log_pos (by norm_num)
  refine le_antisymm (reach_le hd.le (by positivity)) (le_csSup allowed_bounded ⟨hd.le,le_rfl,?_⟩)
  rw [cost_self hd.ne',show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast; linarith

/-- Below the threshold the reach stays away from d. -/
theorem reach_short {c : ℝ} (hc : c < log 4) : ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ d : ℝ, 0 < d → 0 ≤ c*d →
    reach d (c*d) ≤ θ*d := by
  have h2 : c/2 < rate 1 := by
    rw [rate_one]
    have : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
    linarith
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    (rate_continuous.continuousAt.eventually_const_lt h2)
  refine ⟨1-min (δ/2) (1/2),by linarith [min_le_right (δ/2) (1/2:ℝ)],
    by linarith [show 0 < min (δ/2) (1/2:ℝ) by positivity],fun d hd h0 => ?_⟩
  obtain ⟨a1,a2,a3⟩ := reach_mem hd.le h0
  set v := reach d (c*d)
  by_contra hn
  push Not at hn
  have h3 : 1-min (δ/2) (1/2) < v/d := (lt_div_iff₀ hd).mpr hn
  have h4 : v/d ≤ 1 := (div_le_one hd).mpr a2
  have h5 := hb (y:=v/d) (by
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (by linarith)]
    linarith [min_le_left (δ/2) (1/2:ℝ)])
  unfold cost at a3
  have h6 : 2*rate (v/d) ≤ c := by
    refine le_of_mul_le_mul_right ?_ hd
    linarith
  linarith

/-- V grows by a fixed factor. -/
theorem value_step {θ Λ₀ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hΛ : 0 < Λ₀) : ∃ q : ℝ, 0 < q ∧ q < 1 ∧
    ∀ Λ, Λ₀ ≤ Λ → V Λ ≤ (1-q)*V (Λ/θ^2) := by
  have hv0 := value_pos
  have hv := value_positive hΛ
  have ht0 : 0 < θ^2 := by positivity
  have ht : θ^2 < 1 := pow_lt_one₀ hθ.le hθ1 two_ne_zero
  have hr : V 0/V Λ₀ < 1 := (div_lt_one (hv0.trans hv)).mpr hv
  have hr0 : 0 < V 0/V Λ₀ := div_pos hv0 (hv0.trans hv)
  refine ⟨(1-θ^2)*(1-V 0/V Λ₀),mul_pos (by linarith) (by linarith),?_,fun Λ hΛ' => ?_⟩
  · nlinarith
  have h1 := value_chord (t:=θ^2) (L:=Λ/θ^2) ht0.le ht.le
  rw [mul_div_cancel₀ _ ht0.ne'] at h1
  have h2 : V Λ₀ ≤ V (Λ/θ^2) :=
    value_mono (hΛ'.trans ((le_div_iff₀ ht0).mpr (mul_le_of_le_one_right (by linarith) ht.le)))
  have h3 : V 0 ≤ V 0/V Λ₀*V (Λ/θ^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (hv0.trans hv)]; gcongr
  have h4 : (1-θ^2)*V 0 ≤ (1-θ^2)*(V 0/V Λ₀*V (Λ/θ^2)) := by gcongr
  linarith

/-- With too few draws the cost exceeds that of the tables by a fixed factor. -/
theorem threshold_gap {c c₁ c₂ : ℝ} (hc : c < log 4) (hc1 : 0 < c₁) (hc2 : 0 < c₂) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ m : ℕ in atTop, ∀ T d : ℕ, 0 < T → c₁*√(log m) ≤ d → d ≤ c₂*√(log m) →
      log (T/√(m:ℝ)) ≤ c*d → (1+ρ)*tableLead m d ≤ drawCost m T d := by
  have h40 : 0 < log 4 := log_pos (by norm_num)
  obtain ⟨b,hb1,hb2⟩ := exists_between (max_lt hc h40)
  have hcb : c < b := (le_max_left _ _).trans_lt hb1
  have hb0 : 0 < b := (le_max_right _ _).trans_lt hb1
  obtain ⟨b',hbb,hb4⟩ := exists_between hb2
  obtain ⟨θ,hθ,hθ1,hreach⟩ := reach_short hb4
  obtain ⟨q,hq,hq1,hV⟩ := value_step hθ hθ1 (show 0 < 1/(8*c₂^2) by positivity)
  have hs1 : √(1-q) < 1 := by rw [sqrt_lt' one_pos]; linarith
  have hs0 : 0 < √(1-q) := sqrt_pos.mpr (by linarith)
  obtain ⟨ε,hεd⟩ : ∃ ε, ε = (1-√(1-q))/2 := ⟨_,rfl⟩
  have hε : 0 < ε := by linarith
  have hε1 : ε < 1 := by linarith
  have hρ : 1 < (1-ε)/√(1-q) := by rw [one_lt_div hs0]; linarith
  obtain ⟨A₀,hA⟩ := sharp_lower hε hε1
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hgap : Tendsto (fun m : ℕ => √(log (m:ℝ))/log (log m)) atTop atTop := by
    have := (root_div_log 1).comp hL
    simpa only [Function.comp_def,pow_one] using this
  refine ⟨(1-ε)/√(1-q)-1,by linarith,?_⟩
  have hbb' : 0 < b'-b := by linarith
  filter_upwards [hA,hL.eventually_ge_atTop 1,(tendsto_log_atTop.comp hL).eventually_ge_atTop
    (max 1 (max A₀ (log 2))),hgap.eventually_ge_atTop (2/(c₁*min b (b'-b))),eventually_gt_atTop 0]
    with m hA hl1 hll hg hm T d hT hd1 hd2 hTc
  simp only [Function.comp] at hll
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hR : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  set L := log (m:ℝ) with hLd
  have hl0 : 0 < L := by linarith
  have hsl : 0 < √L := sqrt_pos.mpr hl0
  have hll1 : 1 ≤ log L := (le_max_left _ _).trans hll
  have hllA : A₀ ≤ log L := ((le_max_left _ _).trans (le_max_right _ _)).trans hll
  have hll2 : log 2 ≤ log L := ((le_max_right _ _).trans (le_max_right _ _)).trans hll
  have hd' : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd1
  have hd0 : 0 < d := Nat.cast_pos.mp hd'
  have hdl : 2*log L ≤ min b (b'-b)*d := by
    rw [le_div_iff₀ (by linarith),div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hg
    calc _ ≤ √L*(c₁*min b (b'-b)) := hg
      _ = min b (b'-b)*(c₁*√L) := by ring
      _ ≤ _ := by gcongr
  have hdl1 : 2*log L ≤ b*d := hdl.trans (by gcongr; exact min_le_left _ _)
  have hdl2 : 2*log L ≤ (b'-b)*d := hdl.trans (by gcongr; exact min_le_right _ _)
  set X := √(m:ℝ)*exp (b*d) with hX
  have hX1 : 1 ≤ X := by
    have h1 : (1:ℝ) ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hm)
    have h2 : 1 ≤ exp (b*d) := one_le_exp (by positivity)
    nlinarith
  have hTX : T ≤ ⌈X⌉₊ := by
    have h1 : (T:ℝ)/√m ≤ exp (b*d) := by
      rw [← log_le_iff_le_exp (div_pos (Nat.cast_pos.mpr hT) hR)]
      exact hTc.trans (by gcongr)
    rw [div_le_iff₀ hR] at h1
    exact_mod_cast (h1.trans_eq (mul_comm _ _)).trans (Nat.le_ceil X)
  have hU0 : 0 < ⌈X⌉₊ := Nat.ceil_pos.mpr (by linarith)
  have hU1 : b*d ≤ log (⌈X⌉₊/√(m:ℝ)) := by
    rw [le_log_iff_exp_le (by positivity),le_div_iff₀ hR,mul_comm]
    exact Nat.le_ceil X
  have hU2 : log (⌈X⌉₊/√(m:ℝ)) ≤ b*d+log 2 := by
    have h1 : (⌈X⌉₊:ℝ)/√m ≤ exp (b*d)*2 := by
      rw [div_le_iff₀ hR]
      have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ X)).le
      calc _ ≤ X+1 := this
        _ ≤ 2*X := by linarith
        _ = _ := by rw [hX]; ring
    calc _ ≤ log (exp (b*d)*2) := log_le_log (by positivity) h1
      _ = _ := by rw [log_mul (exp_pos _).ne' two_ne_zero,log_exp]
  obtain ⟨r1,r2⟩ := excess_range (T:=⌈X⌉₊) hm hd0 hU0 hl1
  set A := excess m ⌈X⌉₊ d with hAd
  have hA1 : log L ≤ A := by linarith
  have h1 := hA ⌈X⌉₊ d hd0 hU0 (by linarith)
  rw [min_eq_right hA1] at h1
  have h2 : leading m d (b'*d) ≤ leading m d (A+log L) :=
    leading_antitone hd0 (by linarith) (by linarith)
  have hbd : 0 < b'*d := by have : 0 < b' := by linarith
                            positivity
  have h3 := hreach d hd' hbd.le
  have h4 := reach_pos hd' hbd
  have h5 : V (L/(8*(d:ℝ)^2)/θ^2) ≤ V (L/(8*reach d (b'*d)^2)) := by
    refine value_mono ?_
    calc _ = L/(8*(θ*d)^2) := by field_simp
      _ ≤ _ := by gcongr
  have h6 : 1/(8*c₂^2) ≤ L/(8*(d:ℝ)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 := pow_le_pow_left₀ hd'.le hd2 2
    rw [mul_pow,sq_sqrt hl0.le] at h7
    linarith
  have h7 := hV _ h6
  have h8 : tableLead m d ≤ √(1-q)*leading m d (b'*d) := by
    unfold tableLead leading
    calc _ ≤ 2*√((1-q)*(m*V (L/(8*reach d (b'*d)^2)))) := by
          refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) two_pos.le
          calc (m:ℝ)*V (L/(8*(d:ℝ)^2)) ≤ m*((1-q)*V (L/(8*(d:ℝ)^2)/θ^2)) := by gcongr
            _ ≤ m*((1-q)*V (L/(8*reach d (b'*d)^2))) := by gcongr
            _ = _ := by ring
      _ = _ := by rw [sqrt_mul (by linarith)]; ring
  calc _ = (1-ε)*(tableLead m d/√(1-q)) := by ring
    _ ≤ (1-ε)*leading m d (b'*d) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [div_le_iff₀ hs0,mul_comm]; exact h8
    _ ≤ (1-ε)*leading m d (A+log L) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ ≤ drawCost m ⌈X⌉₊ d := h1
    _ ≤ _ := drawCost_antitone hm hTX

/-- The threshold for matching the tables when d is of order √(log m). -/
theorem threshold_iff_any (hm : Tendsto m l atTop) (hT : ∀ᶠ i in l, 0 < T i) {c₁ c₂ : ℝ} (hc1 : 0 < c₁)
    (hc2 : 0 < c₂) (hd1 : ∀ᶠ i in l, c₁*√(log (m i:ℝ)) ≤ d i)
    (hd2 : ∀ᶠ i in l, (d i:ℝ) ≤ c₂*√(log (m i:ℝ))) {S : ι → ℝ}
    (hS : ∀ᶠ i in l, drawCost (m i) (T i) (d i) ≤ S i ∧ S i ≤ earlyDraw (m i) (T i) (d i)) :
    Tendsto (fun i => S i/tableLead (m i) (d i)) l (𝓝 1) ↔
      ∀ c < log 4, ∀ᶠ i in l, c ≤ log (T i/√(m i:ℝ))/d i := by
  have h41 : 1 < log 4 := by
    have h1 := log_lt_sub_one_of_pos (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
    rw [one_div,log_inv] at h1
    have : log 4 = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num,log_pow]; norm_num
    linarith
  have hL : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp (real_top hm)
  have hm0 := hm.eventually_gt_atTop 0
  have hdpos : ∀ᶠ i in l, 0 < d i := by
    filter_upwards [hd1,hL.eventually_ge_atTop 1] with i a1 a2
    have : 0 < √(log (m i:ℝ)) := sqrt_pos.mpr (by linarith)
    exact Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) a1)
  constructor
  · intro h c hc
    obtain ⟨ρ,hρ,hgap⟩ := threshold_gap hc hc1 hc2
    filter_upwards [hm.eventually hgap,hT,hd1,hd2,hdpos,hm0,h.eventually_lt_const
      (show 1 < 1+ρ by linarith),hS] with i a1 a2 a3 a4 a5 a6 a7 a8
    by_contra hn
    rw [not_le,div_lt_iff₀ (Nat.cast_pos.mpr a5)] at hn
    have h1 := (a1 (T i) (d i) a2 a3 a4 hn.le).trans a8.1
    rw [div_lt_iff₀ (tableLead_pos a6)] at a7
    linarith
  · intro h
    refine ratio_one (hm0.mono fun i h => tableLead_pos h) (fun c hc => ?_) fun c hc => ?_
    · obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min (1-c) 1 from lt_min (by linarith) one_pos)
      filter_upwards [hm.eventually (exact_lower h1 (h2.trans_le (min_le_right _ _))),hdpos,hm0,hS]
        with i a1 a2 a3 a4
      refine le_trans ?_ ((a1 (T i) (d i) a2).trans a4.1)
      exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (1-c) 1]) (tableLead_pos a3).le
    · have ha : Tendsto (fun i => log (T i/√(m i:ℝ))/log (log (m i))) l atTop := by
        have hgap : Tendsto (fun i => √(log (m i:ℝ))/log (log (m i))) l atTop := by
          have := (root_div_log 1).comp hL
          simpa only [Function.comp_def,pow_one] using this
        refine tendsto_atTop_mono' l ?_ (hgap.const_mul_atTop hc1)
        filter_upwards [h 1 h41,hd1,hdpos,(tendsto_log_atTop.comp hL).eventually_gt_atTop 0]
          with i a1 a2 a3 a4
        rw [one_le_div (Nat.cast_pos.mpr a3)] at a1
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (a2.trans a1) (le_of_lt a4)
      have h1 := many_draws_any hm hdpos hT ha hS
      obtain ⟨t,ht0,ht1,htc⟩ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1+(1-t))*(√t)⁻¹ ≤ c := by
        have h1 : ContinuousAt (fun t : ℝ => (1+(1-t))*(√t)⁻¹) 1 := by
          refine (continuousAt_const.add (continuousAt_const.sub continuousAt_id)).mul
            (ContinuousAt.inv₀ continuousAt_id.sqrt (by norm_num))
        have h2 := h1.eventually_lt_const (u:=c) (by norm_num; exact hc)
        obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp h2
        refine ⟨1-min (δ/2) (1/2),by linarith [min_le_right (δ/2) (1/2:ℝ)],
          by linarith [show 0 < min (δ/2) (1/2:ℝ) by positivity],(hb ?_).le⟩
        rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (by linarith [show 0 < min (δ/2) (1/2:ℝ) by positivity])]
        linarith [min_le_left (δ/2) (1/2:ℝ)]
      filter_upwards [h (t*log 4) (mul_lt_of_lt_one_left (by linarith) ht1),hdpos,hm0,
        h1.eventually_lt_const (show 1 < 1+(1-t) by linarith)] with i a1 a2 a3 a4
      have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr a2
      rw [le_div_iff₀ hd'] at a1
      rw [div_lt_iff₀ (leading_pos a3 _)] at a4
      have hs : 0 < √t := sqrt_pos.mpr ht0
      have h2 := leading_scale (m:=m i) (x:=log 4*d i) (c:=t) a2 (by positivity) ht0 ht1.le
      rw [← le_inv_mul_iff₀ hs,← mul_assoc] at h2
      have h3 := leading_antitone (m:=m i) a2 (by positivity) a1
      have h4 : leading (m i) (d i) (log 4*d i) = tableLead (m i) (d i) := by
        unfold leading tableLead; rw [reach_four hd']
      rw [h4] at h2
      have h5 := (tableLead_pos (d:=d i) a3).le
      calc _ ≤ _ := a4.le
        _ ≤ (1+(1-t))*((√t)⁻¹*tableLead (m i) (d i)) := by gcongr; exact h3.trans h2
        _ = (1+(1-t))*(√t)⁻¹*tableLead (m i) (d i) := by ring
        _ ≤ _ := by gcongr

theorem threshold_iff (hm : Tendsto m l atTop) (hT : ∀ᶠ i in l, 0 < T i) {c₁ c₂ : ℝ} (hc1 : 0 < c₁)
    (hc2 : 0 < c₂) (hd1 : ∀ᶠ i in l, c₁*√(log (m i:ℝ)) ≤ d i)
    (hd2 : ∀ᶠ i in l, (d i:ℝ) ≤ c₂*√(log (m i:ℝ))) :
    Tendsto (fun i => drawCost (m i) (T i) (d i)/tableLead (m i) (d i)) l (𝓝 1) ↔
      ∀ c < log 4, ∀ᶠ i in l, c ≤ log (T i/√(m i:ℝ))/d i :=
  threshold_iff_any hm hT hc1 hc2 hd1 hd2 ((hm.eventually_gt_atTop 0).mono fun _ h =>
    ⟨le_rfl,draw_early h⟩)

#print axioms JointRanks.Degree.leading_two
#print axioms JointRanks.Degree.many_draws
#print axioms JointRanks.Degree.threshold_iff
end JointRanks.Degree
