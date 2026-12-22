import LateOrder
import StrictGap

/-! Theorem 4, part (iii): when limited draws reach the constant of complete rankings. -/
noncomputable section
namespace JointRanks.Degree
open Finset Filter Topology Real JointRanks.Reading JointRanks.Rare JointRanks.Rankings JointRanks.Hide
variable {ι : Type} {l : Filter ι} {m T d : ι → ℕ}

/-- V is strictly larger than V(0) at every positive argument. -/
theorem value_positive {L : ℝ} (hL : 0 < L) : V 0 < V L := by
  obtain ⟨xs,hf,hs,he⟩ := value_list (L:=L/2) (by linarith)
  have h1 : score L 1 1 xs ≤ V L := le_csSup (attainable_bounded L) ⟨xs,hf,rfl⟩
  rw [score_change (L/2) L,he] at h1
  have h2 : 0 < (L-L/2)*(1-xs.sum)^2 := mul_pos (by linarith) (pow_pos (by linarith) 2)
  exact (value_mono (by linarith : (0:ℝ) ≤ L/2)).trans_lt (by linarith)

/-- The number r_T. -/
def turns (m T d : ℕ) : ℝ := 1+log⁺ (T/turning m d)

theorem one_le_turns (m T d : ℕ) : 1 ≤ turns m T d := by
  unfold turns; linarith [posLog_nonneg (x:=(T:ℝ)/turning m d)]

/-- The excess in terms of the two conditions. -/
theorem excess_low {m T d : ℕ} {X : ℝ} (hm : 1 < m) (hd : 0 < d) (hT : 0 < T) (hX : 0 < X)
    (h1 : exp X ≤ T/√(m:ℝ)) (h2 : X+1 ≤ d*turns m T d/log m) :
    X ≤ excess m T d ∧ X ≤ d*excess m T d/log m := by
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hl : 0 < log (m:ℝ) := log_pos (by exact_mod_cast hm)
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm0
  have hT0 : (0:ℝ) < T := Nat.cast_pos.mpr hT
  rcases le_total (log (m:ℝ)) d with h | h
  · have hb : base m d = √(m:ℝ) :=
      max_eq_right (sqrt_le_sqrt (mul_le_of_le_one_right hm0.le ((div_le_one hd0).mpr h)))
    have h3 : X ≤ excess m T d := by
      unfold excess; rw [hb]; exact (le_log_iff_exp_le (by positivity)).mpr h1
    refine ⟨h3,h3.trans ?_⟩
    rw [le_div_iff₀ hl,mul_comm]
    exact mul_le_mul_of_nonneg_right h (hX.le.trans h3)
  · have hb : base m d = turning m d :=
      max_eq_left (sqrt_le_sqrt (le_mul_of_one_le_right hm0.le ((one_le_div hd0).mpr h)))
    have h4 : (d:ℝ)/log m ≤ 1 := (div_le_one hl).mpr h
    have h5 : X+1 ≤ turns m T d := by
      refine h2.trans ?_
      calc _ = d/log m*turns m T d := by ring
        _ ≤ 1*turns m T d := by gcongr; linarith [one_le_turns m T d]
        _ = _ := one_mul _
    have h6 : turns m T d = 1+excess m T d := by
      unfold turns excess
      rw [hb]
      congr 1
      have h7 : log⁺ ((T:ℝ)/turning m d) = max 0 (log (T/turning m d)) := rfl
      rw [h7]
      refine max_eq_right ?_
      by_contra h8
      have h9 : log⁺ ((T:ℝ)/turning m d) = 0 := by rw [h7]; exact max_eq_left (not_le.mp h8).le
      unfold turns at h5
      rw [h9] at h5; linarith
    rw [h6] at h5 h2
    refine ⟨by linarith,?_⟩
    have h7 : (d:ℝ)*(1+excess m T d)/log m = d/log m+d*excess m T d/log m := by ring
    linarith

/-- The three conditions give the constant of complete rankings. -/
theorem full_enough {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ X : ℝ, ∀ᶠ m : ℕ in atTop, ∀ T d : ℕ,
    0 < d → 0 < T → X ≤ T/√(m:ℝ) → X ≤ d/√(log m) → X ≤ d*turns m T d/log m →
      earlyDraw m T d ≤ (1+ε)*(2*√((1+ε)*V 0*m)) := by
  obtain ⟨A₀,hA⟩ := short_upper hε hε1
  obtain ⟨X,hXd⟩ : ∃ X, X = |A₀|+1/ε+1 := ⟨_,rfl⟩
  have hX1 : 1 ≤ X := by rw [hXd]; have := abs_nonneg A₀; have : 0 < 1/ε := by positivity
                         linarith
  refine ⟨exp X,?_⟩
  filter_upwards [hA,eventually_gt_atTop 1] with m hA hm T d hd hT h1 h2 h3
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hl : 0 < log (m:ℝ) := log_pos (by exact_mod_cast hm)
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have he := add_one_le_exp X
  obtain ⟨p1,p2⟩ := excess_low hm hd hT (by linarith) h1 (he.trans h3)
  have hA0 : 0 < excess m T d := by linarith
  refine (hA T d hd hT ((le_abs_self _).trans (by have : 0 < 1/ε := by positivity
                                                  linarith))).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  unfold leading
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) zero_le_two
  have hr := reach_pos hd0 hA0
  have h4 : log m*X/2 ≤ reach d (excess m T d)^2 := by
    refine le_trans (le_min ?_ ?_) (reach_low hd0 hA0.le)
    · have h5 : X ≤ d/√(log m) := by linarith
      rw [le_div_iff₀ (sqrt_pos.mpr hl)] at h5
      have h6 := pow_le_pow_left₀ (by positivity) h5 2
      rw [mul_pow,sq_sqrt hl.le] at h6
      nlinarith
    · rw [le_div_iff₀ hl] at p2; linarith
  have h5 : log m/(8*reach d (excess m T d)^2) ≤ ε/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h6 : 1 ≤ ε*X := by
      have : 1/ε ≤ X := by linarith [abs_nonneg A₀]
      rw [div_le_iff₀ hε] at this; linarith
    have h7 : ε*(log m*X/2) ≤ ε*reach d (excess m T d)^2 := by gcongr
    nlinarith
  calc _ ≤ (m:ℝ)*((1+4*(ε/4))*V 0) := by
        refine mul_le_mul_of_nonneg_left ?_ hm0.le
        exact (value_mono h5).trans (value_zero (by positivity))
    _ = _ := by ring

/-- A larger value gives a larger constant. -/
theorem gap_constant {v : ℝ} (hv : V 0 < v) : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
    2*√(V 0) < (1-ε)*(2*√v) := by
  have h0 := value_pos
  have h1 : √(V 0) < √v := sqrt_lt_sqrt h0.le hv
  have h2 : 0 < √v := (sqrt_nonneg _).trans_lt h1
  refine ⟨(√v-√(V 0))/(2*√v),by have := sub_pos.mpr h1; positivity,?_,?_⟩
  · rw [div_lt_one (by positivity)]; linarith [sqrt_nonneg (V 0)]
  · have h3 : (1-(√v-√(V 0))/(2*√v))*(2*√v) = √v+√(V 0) := by field_simp; ring
    rw [h3]; linarith

theorem mass_low {c v v' D : ℝ} {m : ℕ} (hc : 0 ≤ c) (h : v ≤ v') (hD : c*(2*√(m*v')) ≤ D) :
    c*(2*√v)*√m ≤ D := by
  refine le_trans ?_ hD
  have h1 : √((m:ℝ)*v) ≤ √(m*v') := by gcongr
  rw [sqrt_mul (Nat.cast_nonneg m)] at h1
  calc _ = c*(2*(√(m:ℝ)*√v)) := by ring
    _ ≤ _ := by gcongr

/-- Bounded reads per ballot, relative to the root of log m, are not enough. -/
theorem forced_positions {K : ℝ} (hK : 0 < K) : ∃ B, 2*√(V 0) < B ∧ ∀ᶠ m : ℕ in atTop,
    ∀ T d : ℕ, 0 < d → (d:ℝ) ≤ K*√(log m) → B*√m ≤ drawCost m T d := by
  obtain ⟨ε,h0,h1,h2⟩ := gap_constant (value_positive (show 0 < 1/(8*K^2) by positivity))
  refine ⟨_,h2,?_⟩
  filter_upwards [exact_lower h0 h1] with m hm T d hd hdK
  refine mass_low (by linarith) (value_mono ?_) (hm T d hd)
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hl : 0 ≤ log (m:ℝ) := log_natCast_nonneg m
  have h3 := pow_le_pow_left₀ hd0.le hdK 2
  rw [mul_pow,sq_sqrt hl] at h3
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The third condition is needed when the first holds. -/
theorem forced_turns {K : ℝ} (hK : 0 < K) : ∃ B, 2*√(V 0) < B ∧ ∃ τ : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ T d : ℕ, 0 < d → 0 < T → τ ≤ T/√(m:ℝ) → d*turns m T d ≤ K*log m →
      B*√m ≤ drawCost m T d := by
  obtain ⟨ε,h0,h1,h2⟩ := gap_constant (value_positive (show 0 < 1/(16*K) by positivity))
  obtain ⟨A₀,hA⟩ := short_lower h0 h1
  obtain ⟨c,_,hc,_,hO⟩ := front_order
  set B := (1-ε)*(2*√(V (1/(16*K)))) with hB
  have hB0 : 0 < B := (by positivity : 0 ≤ 2*√(V 0)).trans_lt h2
  set r := 1+|A₀| with hr
  have hr1 : 1 ≤ r := by linarith [abs_nonneg A₀]
  refine ⟨B,h2,exp (K+1)+exp r*(r*(B/c+1)),?_⟩
  filter_upwards [hA,eventually_gt_atTop 3] with m hA hm T d hd hT hτ hdK
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hl : 0 < log (m:ℝ) := log_pos (by exact_mod_cast (by omega : 1 < m))
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hT0 : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm0
  have hBc : 0 < B/c := div_pos hB0 hc
  have hτ1 : exp (K+1) ≤ T/√(m:ℝ) := le_trans (by
    have : 0 ≤ exp r*(r*(B/c+1)) := by positivity
    linarith) hτ
  have hτ2 : exp r*(r*(B/c+1)) ≤ T/√(m:ℝ) := le_trans (by linarith [exp_pos (K+1)]) hτ
  have hdl : (d:ℝ) < log m := by
    by_contra h
    rw [not_lt] at h
    have h3 : turning m d ≤ √(m:ℝ) :=
      sqrt_le_sqrt (mul_le_of_le_one_right hm0.le ((div_le_one hd0).mpr h))
    have h4 : 0 < turning m d := sqrt_pos.mpr (by positivity)
    have h5 : exp (K+1) ≤ T/turning m d := hτ1.trans (by gcongr)
    have h6 : K+1 ≤ turns m T d := by
      have h7 : K+1 ≤ log (T/turning m d) := (le_log_iff_exp_le (by positivity)).mpr h5
      unfold turns
      linarith [show log (T/turning m d) ≤ log⁺ (T/turning m d) from le_max_right _ _]
    have h7 : log m*(K+1) ≤ d*turns m T d := by gcongr
    linarith
  have hq1 : 1 ≤ log m/d := (one_le_div hd0).mpr hdl.le
  have hq0 : 0 < log m/d := by linarith
  have hb : base m d = turning m d :=
    max_eq_left (sqrt_le_sqrt (le_mul_of_one_le_right hm0.le hq1))
  have ht0 : 0 < turning m d := by rw [← hb]; exact base_pos (by omega)
  have hpl : log⁺ ((T:ℝ)/turning m d) = max 0 (excess m T d) := by unfold excess; rw [hb]; rfl
  rcases lt_or_ge r (turns m T d) with h | h
  · -- a large excess
    have hA1 : |A₀| < excess m T d := by
      unfold turns at h
      rw [hpl,hr,add_lt_add_iff_left,lt_max_iff] at h
      exact h.resolve_left (not_lt.mpr (abs_nonneg _))
    have hA0 : 0 < excess m T d := (abs_nonneg _).trans_lt hA1
    refine mass_low (by linarith) (value_mono ?_) (hA T d hd hT ((le_abs_self _).trans hA1.le))
    have h3 : turns m T d = 1+excess m T d := by
      unfold turns; rw [hpl,max_eq_right hA0.le]
    rw [h3] at hdK
    have h4 := reach_square hd0 (show 0 ≤ 2*excess m T d by linarith)
    have h5 := reach_pos hd0 (show 0 < 2*excess m T d by linarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · -- a bounded excess
    have h3 : (T:ℝ)/turning m d ≤ exp r := by
      have h4 : log (T/turning m d) ≤ r := by
        unfold turns at h
        linarith [show log (T/turning m d) ≤ log⁺ (T/turning m d) from le_max_right _ _]
      exact (log_le_iff_le_exp (by positivity)).mp h4
    have h4 : T/√(m:ℝ) ≤ exp r*√(log m/d) := by
      rw [div_le_iff₀ ht0] at h3
      rw [div_le_iff₀ hs]
      refine h3.trans_eq ?_
      unfold turning
      rw [sqrt_mul hm0.le]; ring
    have h5 : r*(B/c+1) ≤ √(log m/d) := le_of_mul_le_mul_left (hτ2.trans h4) (exp_pos r)
    have h6 : √(log m/d)/r ≤ √(front m T d) := by
      refine le_sqrt_of_sq_le ?_
      rw [div_pow,sq_sqrt hq0.le]
      have h7 : log m/d/turns m T d ≤ front m T d := by
        unfold front turns
        exact (le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      refine le_trans ?_ h7
      have h8 := one_le_turns m T d
      exact div_le_div_of_nonneg_left hq0.le (by linarith) (h.trans (by nlinarith))
    have h7 : B/c ≤ √(front m T d) := by
      refine le_trans ?_ h6
      rw [le_div_iff₀ (by linarith)]; nlinarith
    have hT2 : 2 ≤ T := by
      have h8 : (2:ℝ) ≤ T := by
        have h9 := add_one_le_exp (K+1)
        rw [le_div_iff₀ hs] at hτ1
        have h10 : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ m))
        nlinarith
      exact_mod_cast h8
    refine le_trans ?_ (hO m T d (by omega) hT2 hd).1
    rw [sqrt_mul hm0.le]
    rw [div_le_iff₀ hc] at h7
    calc B*√(m:ℝ) ≤ √(front m T d)*c*√m := by gcongr
      _ = _ := by ring

/-- A sequence that attains the constant leaves every range with a larger constant. -/
theorem leave_range {D X : ι → ℝ} (hm : Tendsto m l atTop)
    (h : Tendsto (fun i => D i/(2*√(V 0*m i))) l (𝓝 1))
    (hD : ∀ K : ℝ, 0 < K → ∃ B, 2*√(V 0) < B ∧ ∀ᶠ i in l, X i ≤ K → B*√(m i) ≤ D i) :
    Tendsto X l atTop := by
  refine tendsto_atTop.mpr fun K => ?_
  obtain ⟨B,hB,hb⟩ := hD (max K 1) (by positivity)
  have hv := sqrt_pos.mpr value_pos
  have h1 : 1 < B/(2*√(V 0)) := by rwa [lt_div_iff₀ (by positivity),one_mul]
  filter_upwards [h.eventually_lt_const h1,hb,(real_top hm).eventually (eventually_gt_atTop 0)]
    with i h2 h3 h4
  have hs := sqrt_pos.mpr h4
  by_contra hc
  have h5 := h3 ((not_le.mp hc).le.trans (le_max_left _ _))
  rw [full_split,div_lt_div_iff₀ (by positivity) (by positivity)] at h2
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ 2*√(V 0))
  linarith

/-- Theorem 4, part (iii). -/
theorem draws_iff_any (hm : Tendsto m l atTop) (hT : ∀ᶠ i in l, 0 < T i) (hd : ∀ᶠ i in l, 0 < d i)
    {S : ι → ℝ}
    (hS : ∀ᶠ i in l, drawCost (m i) (T i) (d i) ≤ S i ∧ S i ≤ earlyDraw (m i) (T i) (d i)) :
    Tendsto (fun i => S i/(2*√(V 0*m i))) l (𝓝 1) ↔
      Tendsto (fun i => (T i:ℝ)/√(m i)) l atTop ∧
      Tendsto (fun i => (d i:ℝ)/√(log (m i))) l atTop ∧
      Tendsto (fun i => d i*turns (m i) (T i) (d i)/log (m i)) l atTop := by
  have hM := real_top hm
  have hm1 := hM.eventually (eventually_gt_atTop 1)
  constructor
  · intro h
    have ha : Tendsto (fun i => (T i:ℝ)/√(m i)) l atTop := by
      refine forced_large hm (fun τ hτ => ?_) h
      obtain ⟨B,h1,h2⟩ := strict_gap hτ
      exact ⟨B,h1,((hm.eventually h2).and hS).mono fun i h h3 =>
        (h.1 (T i) _ (by simp [perDraw]) h3).trans h.2.1⟩
    refine ⟨ha,leave_range hm h fun K hK => ?_,leave_range hm h fun K hK => ?_⟩
    · obtain ⟨B,h1,h2⟩ := forced_positions hK
      refine ⟨B,h1,?_⟩
      filter_upwards [hm.eventually h2,hd,hm1,hS] with i h3 h4 h5 h7 h6
      exact (h3 (T i) (d i) h4 ((div_le_iff₀ (sqrt_pos.mpr (log_pos h5))).mp h6)).trans h7.1
    · obtain ⟨B,h1,τ,h2⟩ := forced_turns hK
      refine ⟨B,h1,?_⟩
      filter_upwards [hm.eventually h2,hd,hT,hm1,ha.eventually_ge_atTop τ,hS]
        with i h3 h4 h5 h6 h7 h9 h8
      exact (h3 (T i) (d i) h4 h5 h7 ((div_le_iff₀ (log_pos h6)).mp h8)).trans h9.1
  · rintro ⟨h1,h2,h3⟩
    refine full_ratio hm (fun C h0 h1 => ?_) fun ε h0 h1' => ?_
    · filter_upwards [hm.eventually (full_lower h0 h1),hS] with i h h2
      exact (h (T i) _ (by simp [perDraw])).trans h2.1
    · have hv := value_pos
      obtain ⟨η,hη0,hη1,hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
          (1+η)*(2*√((1+η)*V 0)) ≤ 2*√(V 0+ε)+ε := by
        have hc : ContinuousAt (fun η : ℝ => (1+η)*(2*√((1+η)*V 0))) 0 := by fun_prop
        have hlt : (fun η : ℝ => (1+η)*(2*√((1+η)*V 0))) 0 < 2*√(V 0+ε)+ε := by
          simp only [add_zero,one_mul]
          have : √(V 0) ≤ √(V 0+ε) := sqrt_le_sqrt (by linarith)
          linarith
        obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (hc.eventually_lt_const hlt)
        refine ⟨min (δ/2) 1,lt_min (by linarith) one_pos,min_le_right _ _,(hb ?_).le⟩
        rw [Real.dist_eq,sub_zero,abs_of_pos (lt_min (by linarith) one_pos)]
        exact (min_le_left _ _).trans_lt (by linarith)
      obtain ⟨X,hX⟩ := full_enough hη0 hη1
      filter_upwards [hm.eventually hX,hd,hT,h1.eventually_ge_atTop X,h2.eventually_ge_atTop X,
        h3.eventually_ge_atTop X,hS] with i a1 a2 a3 a4 a5 a6 a7
      refine (a7.2.trans (a1 (T i) (d i) a2 a3 a4 a5 a6)).trans ?_
      rw [sqrt_mul (by positivity)]
      calc _ = (1+η)*(2*√((1+η)*V 0))*√(m i) := by ring
        _ ≤ _ := by gcongr

theorem draws_iff (hm : Tendsto m l atTop) (hT : ∀ᶠ i in l, 0 < T i) (hd : ∀ᶠ i in l, 0 < d i) :
    Tendsto (fun i => drawCost (m i) (T i) (d i)/(2*√(V 0*m i))) l (𝓝 1) ↔
      Tendsto (fun i => (T i:ℝ)/√(m i)) l atTop ∧
      Tendsto (fun i => (d i:ℝ)/√(log (m i))) l atTop ∧
      Tendsto (fun i => d i*turns (m i) (T i) (d i)/log (m i)) l atTop :=
  draws_iff_any hm hT hd ((hm.eventually_gt_atTop 0).mono fun _ h => ⟨le_rfl,draw_early h⟩)

#print axioms JointRanks.Degree.draws_iff
end JointRanks.Degree
