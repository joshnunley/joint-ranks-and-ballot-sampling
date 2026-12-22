import BudgetUpper

/-! Leading constants for a limit on the total number of reads. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare
variable {ι : Type} {l : Filter ι} {m N : ι → ℕ}

/-- So few reads that one read is as good. -/
theorem budget_small_any (hm : Tendsto m l atTop) (hN1 : ∀ᶠ i in l, 1 ≤ N i)
    (hN : Tendsto (fun i => (N i:ℝ)^2/√((m i:ℝ)*log (m i))) l (𝓝 0)) {S : ι → ℝ}
    (hS : ∀ᶠ i in l, readCost (m i) (N i) ≤ S i ∧ S i ≤ earlyRead (m i) (N i)) :
    Tendsto (fun i => S i/√((m i:ℝ)*log (m i)/2)) l (𝓝 1) := by
  have hM := real_top hm
  have hg : Tendsto (fun i => log (m i:ℝ)/2) l atTop :=
    (tendsto_log_atTop.comp hM).atTop_div_const (by norm_num)
  have he (i) : (m i:ℝ)*log (m i)/2 = (m i:ℝ)*(log (m i)/2) := by ring
  simp only [he]
  refine ratio_one ?_ (fun c hc => ((budget_low hm hN1 hN hc).and hS).mono
    fun i h => h.1.trans h.2.1) fun c hc => ?_
  · filter_upwards [hM.eventually (eventually_ge_atTop 1),
      hg.eventually (eventually_gt_atTop 0)] with i h1 h2
    exact sqrt_pos.mpr (mul_pos (by linarith) h2)
  · refine upper_limit (B:=1) hg zero_le_one ?_ hc
    filter_upwards [hM.eventually (eventually_ge_atTop 1),hN1,hS] with i h1 h2 h3
    have h0 : (0:ℝ) < m i := by linarith
    have hs : 0 < √(m i:ℝ) := sqrt_pos.mpr h0
    have hc : 0 < ⌈√(m i:ℝ)⌉₊ := Nat.ceil_pos.mpr hs
    refine h3.2.trans ((harmonic_upper (Nat.cast_pos.mp h0) (by simp [altogether]) ⟨0,h2⟩
      (altogether_one h2 _) hc).trans (add_le_add ?_ ?_))
    · exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (H_root h1) h0.le)
    · rw [one_mul,div_le_iff₀ (Nat.cast_pos.mpr hc)]
      calc (m i:ℝ) = √(m i:ℝ)*√(m i:ℝ) := (mul_self_sqrt h0.le).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hs.le

theorem budget_small (hm : Tendsto m l atTop) (hN1 : ∀ᶠ i in l, 1 ≤ N i)
    (hN : Tendsto (fun i => (N i:ℝ)^2/√((m i:ℝ)*log (m i))) l (𝓝 0)) :
    Tendsto (fun i => readCost (m i) (N i)/√((m i:ℝ)*log (m i)/2)) l (𝓝 1) :=
  budget_small_any hm hN1 hN ((hm.eventually_gt_atTop 0).mono fun _ h => ⟨le_rfl,read_early h⟩)

theorem four_pow_ge {G : ℝ} (_hG : 0 ≤ G) : 8*rexp G ≤ 2^(⌈2*G⌉₊+3) := by
  have h1 : rexp G ≤ 2^⌈2*G⌉₊ := by
    have h2 : (1:ℝ)/2 ≤ log 2 := by
      have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
      linarith
    have h3 : (2:ℝ)^⌈2*G⌉₊ = rexp (⌈2*G⌉₊*log 2) := by
      rw [exp_nat_mul,exp_log (by norm_num)]
    rw [h3]
    refine exp_le_exp.mpr ?_
    calc G = 2*G*(1/2) := by ring
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) h2 (by norm_num) (Nat.cast_nonneg _)
  rw [pow_add]
  linarith

theorem ceil_log {x : ℝ} (hx : 1 ≤ x) : H ⌈x⌉₊ ≤ log x + 2 := by
  have h3 : (⌈x⌉₊:ℝ) ≤ 2*x := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ x by linarith)).le
    linarith
  have h4 : (0:ℝ) < ⌈x⌉₊ := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by linarith))
  have h5 := log_le_log h4 h3
  rw [log_mul (by norm_num) (by linarith)] at h5
  have := H_le_log ⌈x⌉₊
  have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  linarith

theorem head_bound {M G h B ε : ℝ} (hM : 0 ≤ M) (hG : 0 < G) (hh : h ≤ G+2)
    (hB : (B+√2)/√G ≤ ε) : √(M*h)+B*√M ≤ √(M*G)+ε*√(M*G) := by
  have hr : 0 < √G := sqrt_pos.mpr hG
  rw [div_le_iff₀ hr] at hB
  have h2 : √h ≤ √G+√2 := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have e1 := sq_sqrt hG.le
    have e2 := sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [mul_nonneg hr.le (sqrt_nonneg (2:ℝ))]
  rw [sqrt_mul hM,sqrt_mul hM]
  have h3 : √h+B ≤ √G+ε*√G := by linarith
  calc _ = √M*(√h+B) := by ring
    _ ≤ √M*(√G+ε*√G) := mul_le_mul_of_nonneg_left h3 (sqrt_nonneg _)
    _ = _ := by ring

theorem deep_bound {M G a n δ S Q ε : ℝ} (hn : 0 < n) (hδ : 0 < δ) (hS : 0 < S) (_hG : 0 ≤ G)
    (ha0 : 0 ≤ a) (ha : a ≤ 3*G) (hSS : S^2 = M*G) (hSQ : S ≤ Q) (hε : 576/δ^2*(Q/n^2) ≤ ε) :
    64*a^2*M^2/(n^2*(δ*S)^2) ≤ ε*S := by
  have h1 : a^2*M^2 ≤ 9*(S^2)^2 := by
    rw [hSS]
    calc a^2*M^2 ≤ (3*G)^2*M^2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 ha 2) (sq_nonneg _)
      _ = _ := by ring
  have h2 : 576/δ^2*(S/n^2) ≤ ε := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hε
    exact div_le_div_of_nonneg_right hSQ (sq_nonneg _)
  calc _ = 64*(a^2*M^2)/(n^2*(δ*S)^2) := by ring
    _ ≤ 64*(9*(S^2)^2)/(n^2*(δ*S)^2) := by gcongr
    _ = 576/δ^2*(S/n^2)*S := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hS.le

/-- The middle range. -/
theorem budget_medium_any (hR : Tendsto (fun i => √(m i:ℝ)/N i) l atTop)
    (hN : Tendsto (fun i => (N i:ℝ)^2/√((m i:ℝ)*log (m i))) l atTop) {F : ι → ℝ}
    (hF : ∀ᶠ i in l, readCost (m i) (N i) ≤ F i ∧ F i ≤ earlyRead (m i) (N i)) :
    Tendsto (fun i => F i/√((m i:ℝ)*log (√(m i:ℝ)/N i))) l (𝓝 1) := by
  have hN0 := scarcity_draws hR
  have hm := scarcity_field hR
  have hM := real_top hm
  let G (i : ι) : ℝ := log (√(m i:ℝ)/N i)
  have hG : Tendsto G l atTop := tendsto_log_atTop.comp hR
  refine ratio_one ?_ (fun c hc => ((budget_middle hR hN hc).and hF).mono
    fun i h => h.1.trans h.2.1) fun c hc => ?_
  · filter_upwards [hM.eventually (eventually_ge_atTop 1),
      hG.eventually (eventually_gt_atTop 0)] with i h1 h2
    exact sqrt_pos.mpr (mul_pos (by linarith) h2)
  -- fixed small parameter
  set δ : ℝ := min 1 ((c-1)/12)
  have hδ : 0 < δ := lt_min one_pos (by linarith)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : 3*δ ≤ (c-1)/4 := by linarith [min_le_right 1 ((c-1)/12)]
  let s (i : ι) : ℕ := ⌈√(G i)⌉₊
  have hs : Tendsto s l atTop := tendsto_nat_ceil_atTop.comp (tendsto_sqrt_atTop.comp hG)
  have hpow : ∀ᶠ i in l, 256*(s i:ℝ)^2/δ^2 ≤ 2^(s i) := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1:ℝ) < 2 by norm_num)).comp hs
    filter_upwards [h1.eventually (gt_mem_nhds (show (0:ℝ) < δ^2/256 by positivity))] with i h
    simp only [Function.comp] at h
    rw [div_lt_iff₀ (by positivity)] at h
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the terms of lower order
  have t1 : Tendsto (fun i => (2*tailTotal+1+√2)/√(G i)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hG)
  have t2 : Tendsto (fun i => √((s i:ℝ)/G i)) l (𝓝 0) := by
    have h1 : Tendsto (fun i => (s i:ℝ)/G i) l (𝓝 0) := by
      have h2 : Tendsto (fun i => 2/√(G i)) l (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp hG)
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [hG.eventually (eventually_gt_atTop 0)] with i h
        positivity
      · filter_upwards [hG.eventually (eventually_ge_atTop 1)] with i h
        have h3 : 1 ≤ √(G i) := one_le_sqrt.mpr h
        have h4 := (Nat.ceil_lt_add_one (sqrt_nonneg (G i))).le
        have h5 := mul_self_sqrt (show 0 ≤ G i by linarith)
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        have : (s i:ℝ) ≤ 2*√(G i) := by unfold s; linarith
        nlinarith
    have := (continuous_sqrt.tendsto 0).comp h1
    rw [sqrt_zero] at this
    exact this
  have t3 : Tendsto (fun i => 576/δ^2*(√((m i:ℝ)*log (m i))/(N i:ℝ)^2)) l (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp hN).const_mul (576/δ^2)
    rw [mul_zero] at this
    refine this.congr fun i => ?_
    simp only [Function.comp,inv_div]
  have hc4 : 0 < (c-1)/4 := by linarith
  have hN8 : ∀ᶠ i in l, 8 ≤ N i := by
    have h1 := hN.eventually (eventually_ge_atTop 64)
    filter_upwards [h1,hM.eventually (eventually_ge_atTop (rexp 1))] with i h1 h2
    have h3 : 1 ≤ log (m i:ℝ) := (le_log_iff_exp_le ((exp_pos 1).trans_le h2)).mpr h2
    have h4 : (1:ℝ) ≤ m i := by linarith [add_one_le_exp (1:ℝ)]
    have h5 : 1 ≤ √((m i:ℝ)*log (m i)) := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le h4 h3)
    rw [le_div_iff₀ (by linarith)] at h1
    have h6 : (8:ℝ)^2 ≤ (N i:ℝ)^2 := by nlinarith
    exact_mod_cast le_of_sq_le_sq h6 (Nat.cast_nonneg _)
  filter_upwards [hm.eventually (eventually_ge_atTop 4),hN8,hR.eventually (eventually_ge_atTop 1),
    hG.eventually (eventually_ge_atTop 4),hs.eventually (eventually_ge_atTop 2),hpow,
    t1.eventually (gt_mem_nhds hc4),t2.eventually (gt_mem_nhds hc4),t3.eventually (gt_mem_nhds hc4),
    hF] with i a1 a2 a3 a4 a5 a6 a7 a8 a9 b0
  have hm0 : (0:ℝ) < m i := by exact_mod_cast (by omega : 0 < m i)
  have hNp : (0:ℝ) < N i := by exact_mod_cast (by omega : 0 < N i)
  have hrt : 0 < √(m i:ℝ) := sqrt_pos.mpr hm0
  have hG0 : 0 < G i := by linarith
  have hx : rexp (G i) = √(m i:ℝ)/N i := exp_log (by positivity)
  have hNm : (N i:ℝ) ≤ √(m i:ℝ) := (one_le_div hNp).mp a3
  let x : ℝ := √(m i:ℝ)/N i
  let h : ℕ := ⌈x⌉₊
  let a : ℕ := ⌈2*G i⌉₊+3
  have ha : (a:ℝ) ≤ 3*G i := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 2*G i by linarith)).le
    unfold a; push_cast; linarith
  have hGs : G i ≤ (s i:ℝ)^2 := by
    calc G i = √(G i)^2 := (sq_sqrt hG0.le).symm
      _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) (Nat.le_ceil _) 2
  set S := √((m i:ℝ)*G i)
  have hS : 0 < S := sqrt_pos.mpr (mul_pos hm0 hG0)
  have hSS : S^2 = m i*G i := sq_sqrt (mul_pos hm0 hG0).le
  have hSe : S = √(m i:ℝ)*√(G i) := sqrt_mul hm0.le _
  have key := budget_upper (m:=m i) (N:=N i) a1 a2 hNm (h:=h) (Nat.ceil_pos.mpr (by linarith))
    (Nat.le_ceil _) (s:=s i) (a:=a)
    (by calc (4:ℝ) = 2^2 := by norm_num
          _ ≤ 2^(s i) := pow_le_pow_right₀ (by norm_num) a5)
    (by omega) (by rw [← hx]; exact four_pow_ge hG0.le) (E:=δ*S) (by positivity)
    (by
      have e1 : S ≤ √(m i:ℝ)*G i := by
        rw [hSe]
        have : √(G i) ≤ G i := sqrt_le_iff.mpr ⟨hG0.le,by nlinarith⟩
        gcongr
      have e2 : G i ≤ a := by
        have := Nat.le_ceil (2*G i)
        unfold a; push_cast; linarith
      calc (N i:ℝ)*(δ*S) ≤ √(m i:ℝ)*(1*(√(m i:ℝ)*G i)) := by gcongr
        _ = m i*G i := by rw [one_mul,← mul_assoc,mul_self_sqrt hm0.le]
        _ ≤ m i*a := by gcongr
        _ = _ := by ring)
    (by
      rw [mul_pow,hSS]
      have e1 : 144*(s i:ℝ)^2 ≤ 2^(s i)*δ^2 := by
        rw [div_le_iff₀ (by positivity)] at a6
        nlinarith [sq_nonneg (s i:ℝ)]
      calc 16*(a:ℝ)^2*m i ≤ 16*(3*G i)^2*m i := by gcongr
        _ = 144*G i*(m i*G i) := by ring
        _ ≤ 144*(s i:ℝ)^2*(m i*G i) := by gcongr
        _ ≤ 2^(s i)*δ^2*(m i*G i) := by gcongr
        _ = _ := by ring)
  have b1 : √((m i:ℝ)*H h) + (2*tailTotal+1)*√(m i:ℝ) ≤ S + (c-1)/4*S :=
    head_bound hm0.le hG0 (ceil_log a3) a7.le
  have b2 : √((m i:ℝ)*s i) ≤ (c-1)/4*S := by
    have : √((m i:ℝ)*s i) = √((s i:ℝ)/G i)*S := by
      rw [← sqrt_mul (by positivity)]
      congr 1
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right a8.le hS.le
  have b3 : 64*(a:ℝ)^2*(m i:ℝ)^2/((N i:ℝ)^2*(δ*S)^2) ≤ (c-1)/4*S := by
    refine deep_bound hNp hδ hS hG0.le (Nat.cast_nonneg _) ha hSS ?_ a9.le
    refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ hm0.le)
    refine log_le_log (by positivity) ?_
    have h1N : (1:ℝ) ≤ N i := by exact_mod_cast (by omega : 1 ≤ N i)
    have h1m : (1:ℝ) ≤ m i := by exact_mod_cast (by omega : 1 ≤ m i)
    exact (div_le_self hrt.le h1N).trans (sqrt_le_iff.mpr ⟨hm0.le,by nlinarith⟩)
  have b4 : 3*(δ*S) ≤ (c-1)/4*S := by
    calc _ = 3*δ*S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ2 hS.le
  change _ ≤ c*S
  linarith [b0.2]

theorem budget_medium (hR : Tendsto (fun i => √(m i:ℝ)/N i) l atTop)
    (hN : Tendsto (fun i => (N i:ℝ)^2/√((m i:ℝ)*log (m i))) l atTop) :
    Tendsto (fun i => readCost (m i) (N i)/√((m i:ℝ)*log (√(m i:ℝ)/N i))) l (𝓝 1) :=
  budget_medium_any hR hN (((scarcity_field hR).eventually_gt_atTop 0).mono fun _ h =>
    ⟨le_rfl,read_early h⟩)

theorem scale_pos (hm : Tendsto m l atTop) : ∀ᶠ i in l, 0 < √((m i:ℝ)*log (m i)) := by
  filter_upwards [(real_top hm).eventually (eventually_gt_atTop 1)] with i h
  exact sqrt_pos.mpr (mul_pos (by linarith) (log_pos h))

#print axioms JointRanks.Reading.budget_small
#print axioms JointRanks.Reading.budget_medium
end JointRanks.Reading
