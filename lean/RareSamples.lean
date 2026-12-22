import RareLimit

/-! Lower bounds for complete ballots: one draw, and any number of draws of
smaller order than the square root of the number of candidates. -/
noncomputable section
namespace JointRanks.Rare
open Finset Filter Topology Real JointRanks.Reading
variable {ι : Type} {l : Filter ι} {m T h L : ι → ℕ}

theorem log_pow_root (n : ℕ) : Tendsto (fun x : ℝ => log x^n/√x) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp tendsto_sqrt_atTop
  have h2 := h1.const_mul ((2:ℝ)^n)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  simp only [Function.comp,one_mul,add_zero]
  rw [log_sqrt hx,div_pow]
  field_simp

theorem loglog_ratio : Tendsto (fun x : ℝ => log (log x)/log x) atTop (𝓝 0) := by
  have h1 := (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_log_atTop
  simpa [Function.comp_def] using h1

theorem root_div_log (n : ℕ) : Tendsto (fun x : ℝ => √x/log x^n) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => log x^n/√x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨log_pow_root n,?_⟩
    filter_upwards [eventually_gt_atTop 1] with x hx
    have := log_pos hx
    have : 0 < √x := sqrt_pos.mpr (by linarith)
    exact Set.mem_Ioi.mpr (by positivity)
  refine h1.inv_tendsto_nhdsGT_zero.congr fun x => ?_
  simp

/-- The harmonic number of a root up to logarithms is half the logarithm. -/
theorem half_log (n : ℕ) {c : ℝ} (hc : c < 1) :
    ∀ᶠ x : ℝ in atTop, c*(log x/2) ≤ H ⌊√x/log x^n⌋₊ := by
  have h1 := (loglog_ratio.const_mul (2*(n:ℝ))).const_sub 1
  rw [mul_zero,sub_zero] at h1
  filter_upwards [h1.eventually (lt_mem_nhds hc),eventually_gt_atTop 1] with x h hx
  have hl := log_pos hx
  have hs : 0 < √x := sqrt_pos.mpr (by linarith)
  have h2 : log (√x/log x^n) ≤ H ⌊√x/log x^n⌋₊ :=
    (log_le_log (by positivity) (Nat.lt_floor_add_one _).le).trans (log_le_H _)
  rw [log_div hs.ne' (by positivity),log_sqrt (by linarith),log_pow] at h2
  refine le_trans ?_ h2
  calc c*(log x/2) ≤ (1-2*n*(log (log x)/log x))*(log x/2) :=
        mul_le_mul_of_nonneg_right h.le (by linarith)
    _ = _ := by field_simp

/-- A bound in terms of a harmonic number passes to an equivalent quantity. -/
theorem transfer {D H' g : ι → ℝ} (hD : ∀ i, 0 ≤ D i)
    (h1 : ∀ c : ℝ, c < 1 → ∀ᶠ i in l, c*√((m i:ℝ)*H' i) ≤ D i)
    (h2 : ∀ c : ℝ, c < 1 → ∀ᶠ i in l, c*g i ≤ H' i) {c : ℝ} (hc : c < 1) :
    ∀ᶠ i in l, c*√((m i:ℝ)*g i) ≤ D i := by
  rcases le_or_gt c 0 with h0 | h0
  · exact Eventually.of_forall fun i =>
      (mul_nonpos_of_nonpos_of_nonneg h0 (sqrt_nonneg _)).trans (hD i)
  have hs : √c < 1 := by rw [← sqrt_one]; exact sqrt_lt_sqrt h0.le hc
  filter_upwards [h1 _ hs,h2 c hc] with i h3 h4
  refine le_trans ?_ h3
  have e : c*√((m i:ℝ)*g i) = √c*√((m i:ℝ)*(c*g i)) := by
    rw [show (m i:ℝ)*(c*g i) = c*((m i:ℝ)*g i) by ring,sqrt_mul h0.le,← mul_assoc,mul_self_sqrt h0.le]
  rw [e]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))) (sqrt_nonneg _)

theorem distortion_nonneg (T m : ℕ) (limit : Asked T m → Prop) : 0 ≤ distortion T m limit :=
  Real.sInf_nonneg fun _ hF => hF.1

/-- Size of the pool. -/
def poolSize (m : ℕ) : ℕ := ⌊(m:ℝ)/log m⌋₊

theorem real_top (hm : Tendsto m l atTop) : Tendsto (fun i => (m i:ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp hm

theorem pool_ge (hm : Tendsto m l atTop) : ∀ᶠ i in l, (m i:ℝ)/(2*log (m i)) ≤ poolSize (m i) := by
  have hd : Tendsto (fun x : ℝ => x/log x) atTop atTop := by
    have := (root_div_log 1).atTop_mul_atTop₀ tendsto_sqrt_atTop
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [pow_one,div_mul_eq_mul_div,mul_self_sqrt hx]
  filter_upwards [(hd.comp (real_top hm)).eventually (eventually_ge_atTop 2)] with i hi
  simp only [Function.comp] at hi
  have h1 := Nat.lt_floor_add_one ((m i:ℝ)/log (m i))
  unfold poolSize
  have : (m i:ℝ)/(2*log (m i)) = (m i:ℝ)/log (m i)/2 := by field_simp
  rw [this]
  linarith

theorem pool_limits (hm : Tendsto m l atTop) (hh : ∀ᶠ i in l, 0 < h i)
    (hs : Tendsto (fun i => (h i:ℝ)*log (m i)^2/√(m i)) l (𝓝 0)) :
    (∀ᶠ i in l, 0 < poolSize (m i)) ∧ (∀ᶠ i in l, poolSize (m i) ≤ m i) ∧
    Tendsto (fun i => (poolSize (m i):ℝ)/m i) l (𝓝 0) ∧
    Tendsto (fun i => (groupSize (m i) (h i):ℝ)/poolSize (m i)) l (𝓝 0) ∧
    Tendsto (fun i => H (h i)*h i*m i/(groupSize (m i) (h i)*poolSize (m i))) l (𝓝 0) := by
  have hR := real_top hm
  have hlog : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp hR
  have hm0 := hR.eventually (eventually_gt_atTop 0)
  have hl2 := hlog.eventually (eventually_ge_atTop 2)
  have hle (i) (h : 2 ≤ log (m i:ℝ)) : (poolSize (m i):ℝ) ≤ m i/log (m i) :=
    Nat.floor_le (by positivity)
  have hH : ∀ᶠ i in l, H (h i) ≤ log (m i) := by
    filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one),hm0,hl2,hh] with i h1 hm h2 hh
    have hs0 : 0 < √(m i:ℝ) := sqrt_pos.mpr hm
    rw [div_lt_one hs0] at h1
    have hh' : (0:ℝ) < h i := Nat.cast_pos.mpr hh
    have h3 : (h i:ℝ) ≤ √(m i:ℝ) :=
      (le_mul_of_one_le_right hh'.le (by nlinarith)).trans h1.le
    have h4 := log_le_log hh' h3
    rw [log_sqrt hm.le] at h4
    linarith [H_le_log (h i)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [pool_ge hm,hm0,hl2] with i h1 hm h2
    have : (0:ℝ) < poolSize (m i) := lt_of_lt_of_le (by positivity) h1
    exact_mod_cast this
  · filter_upwards [hm0,hl2] with i hm h2
    have := (hle i h2).trans (div_le_self hm.le (by linarith))
    exact_mod_cast this
  · refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_
      (tendsto_inv_atTop_zero.comp hlog)
    filter_upwards [hm0,hl2] with i hm h2
    rw [div_le_iff₀ hm]
    refine (hle i h2).trans (le_of_eq ?_)
    simp only [Function.comp]
    field_simp
  · have hz := ((log_pow_root 2).comp hR).const_mul 4
    rw [mul_zero] at hz
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hz
    filter_upwards [pool_ge hm,hm0,hl2,hH,hR.eventually (eventually_ge_atTop 1),hh]
      with i h1 hm h2 hH hm1 hh
    have hs0 : 0 < √(m i:ℝ) := sqrt_pos.mpr hm
    have hs1 : 1 ≤ √(m i:ℝ) := one_le_sqrt.mpr hm1
    have hss := mul_self_sqrt hm.le
    have hK : (groupSize (m i) (h i):ℝ) ≤ 2*(√(m i:ℝ)*log (m i)) := by
      have e1 : √((m i:ℝ)*H (h i)) ≤ √(m i:ℝ)*log (m i) := by
        rw [sqrt_mul hm.le]
        refine mul_le_mul_of_nonneg_left ?_ hs0.le
        exact (sqrt_le_sqrt hH).trans (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
      have e2 := (Nat.ceil_lt_add_one (sqrt_nonneg ((m i:ℝ)*H (h i)))).le
      have e3 : 1 ≤ √(m i:ℝ)*log (m i) := by nlinarith
      unfold groupSize
      linarith
    simp only [Function.comp]
    calc _ ≤ 2*(√(m i:ℝ)*log (m i))/((m i:ℝ)/(2*log (m i))) := by gcongr
      _ = 4*(log (m i)^2/√(m i)) := by
          rw [show (m i:ℝ) = √(m i:ℝ)*√(m i:ℝ) from hss.symm]
          rw [hss]
          field_simp
          nlinarith
  · have hz := hs.const_mul 2
    rw [mul_zero] at hz
    refine squeeze_zero' (Eventually.of_forall fun i =>
      div_nonneg (mul_nonneg (mul_nonneg (H_nonneg _) (by positivity)) (by positivity))
        (by positivity)) ?_ hz
    filter_upwards [pool_ge hm,hm0,hl2,hH,hh] with i h1 hm h2 hH hh
    have hs0 : 0 < √(m i:ℝ) := sqrt_pos.mpr hm
    have hss := mul_self_sqrt hm.le
    calc _ ≤ log (m i)*h i*m i/(√(m i)*((m i:ℝ)/(2*log (m i)))) := by
          have := group_root (m:=m i) hh
          gcongr
      _ = 2*(h i*log (m i)^2/√(m i)) := by field_simp

theorem single_lower (hm : Tendsto m l atTop) {c : ℝ} (hc : c < 1) :
    ∀ᶠ i in l, c*√((m i:ℝ)*(log (m i)/2)) ≤ sampleCost (m i) 1 := by
  have hR := real_top hm
  have hlog : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp hR
  let h (i : ι) : ℕ := ⌊√(m i:ℝ)/log (m i)^3⌋₊
  have hh : Tendsto h l atTop := tendsto_nat_floor_atTop.comp ((root_div_log 3).comp hR)
  have hh0 := hh.eventually (eventually_gt_atTop 0)
  have hle : ∀ᶠ i in l, (h i:ℝ) ≤ √(m i:ℝ)/log (m i)^3 := by
    filter_upwards [hlog.eventually (eventually_gt_atTop 0)] with i hi
    exact Nat.floor_le (by positivity)
  have hinv := tendsto_inv_atTop_zero.comp hlog
  have hs : Tendsto (fun i => (h i:ℝ)*log (m i)^2/√(m i)) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hinv
    filter_upwards [hle,hlog.eventually (eventually_gt_atTop 0),
      hR.eventually (eventually_gt_atTop 0)] with i h1 h2 h3
    have hs0 : 0 < √(m i:ℝ) := sqrt_pos.mpr h3
    calc _ ≤ √(m i:ℝ)/log (m i)^3*log (m i)^2/√(m i) := by gcongr
      _ = _ := by simp only [Function.comp]; field_simp
  obtain ⟨p1,p2,p3,p4,p5⟩ := pool_limits hm hh0 hs
  have hhK : Tendsto (fun i => (h i:ℝ)/groupSize (m i) (h i)) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hinv
    filter_upwards [hle,hlog.eventually (eventually_ge_atTop 1),
      hR.eventually (eventually_gt_atTop 0),hh0] with i h1 h2 h3 hh
    have hs0 : 0 < √(m i:ℝ) := sqrt_pos.mpr h3
    calc _ ≤ √(m i:ℝ)/log (m i)^3/√(m i) := by
          have := group_root (m:=m i) hh
          gcongr
      _ = (log (m i)^3)⁻¹ := by field_simp
      _ ≤ (log (m i))⁻¹ := inv_anti₀ (by linarith) (le_self_pow₀ h2 (by norm_num))
  have hκ : Tendsto (fun i => (1-(h i:ℝ)/groupSize (m i) (h i))⁻¹) l (𝓝 1) := by
    have := (hhK.const_sub 1).inv₀ (by norm_num)
    simpa using this
  refine transfer (H':=fun i => H (h i)) (fun i => distortion_nonneg _ _ _) (fun c hc => ?_)
    (fun c hc => hR.eventually (half_log 3 hc)) hc
  refine rare_asymptotic (T:=fun _ => 1) (h:=h) (L:=fun i => poolSize (m i)) (θ:=fun _ => 0)
    (ε:=fun _ => 0) (fun _ m => perDraw m) (Eventually.of_forall fun i _ => by simp) hm hh p1 p2
    (Eventually.of_forall fun _ => ⟨0,by simp⟩) (Eventually.of_forall fun _ => le_rfl)
    tendsto_const_nhds hκ (Eventually.of_forall fun _ => le_rfl) tendsto_const_nhds p3 p4 p5 ?_ hc
  filter_upwards [hh0,hhK.eventually (gt_mem_nhds zero_lt_one),
    p4.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),p1] with i hh h1 h2 h3 o hL ho r
  set K := groupSize (m i) (h i)
  have hK0 : 0 < K := by
    have h5 : (0:ℝ) < m i := by
      have := Nat.cast_pos (α:=ℝ).mpr h3
      have h6 : (poolSize (m i):ℝ) ≤ m i := by exact_mod_cast (by omega : poolSize (m i) ≤ m i)
      linarith
    exact Nat.cast_pos.mp ((sqrt_pos.mpr h5).trans_le (group_root (m:=m i) hh))
  have hhK : h i < K := by
    rw [div_lt_one (Nat.cast_pos.mpr hK0)] at h1; exact_mod_cast h1
  have hKL : h i + K ≤ poolSize (m i) := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr h3)] at h2
    have h5 : (h i:ℝ) < K := by exact_mod_cast hhK
    have : (h i:ℝ)+K ≤ poolSize (m i) := by linarith
    exact_mod_cast this
  have hz := marking_sizes hh hhK hKL le_rfl zero_lt_one
  have hb := marking_balance hh hhK le_rfl zero_lt_one
  rw [sub_zero,mul_one] at hb
  have hlt : (h i:ℝ)/K < 1 := h1
  obtain ⟨X,x0,x1,x2,x3⟩ := draws_hyp (κ:=(1-(h i:ℝ)/K)⁻¹) (inv_nonneg.mpr (by linarith)) hz
    (compared_one hz.p0 hz.p1 hh hhK hb) r
  have he : stale (poolSize (m i)) K (h i) 1 (marking 0 (h i) K) = 0 := by simp [stale]
  rw [he] at x2 x3
  exact ⟨X,x0,x1,x2,x3⟩

#print axioms JointRanks.Rare.single_lower
end JointRanks.Rare
