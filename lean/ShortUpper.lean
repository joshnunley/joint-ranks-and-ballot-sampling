import SizeChoice
import MiddleCover
import DrawOrder

/-! The upper bound of Theorem 6 whose main term is 2√(m V(ℓ/(8u²))), where u is the
largest degree allowed by the logarithm of T / max(T₀, √m). -/
noncomputable section
namespace JointRanks.Degree
open Finset Real JointRanks.Reading JointRanks.Rare Filter

/-- The number of draws from which the logarithm A is counted. -/
def base (m d : ℕ) : ℝ := max (turning m d) √m
/-- The number A. -/
def excess (m T d : ℕ) : ℝ := log (T/base m d)
/-- The leading term D(x) = 2√(m V(ℓ/(8u²))) for u = u_x. -/
def leading (m d : ℕ) (x : ℝ) : ℝ := 2*√((m:ℝ)*V (log m/(8*(reach d x)^2)))

theorem base_pos {m d : ℕ} (hm : 0 < m) : 0 < base m d :=
  lt_of_lt_of_le (sqrt_pos.mpr (Nat.cast_pos.mpr hm)) (le_max_right _ _)

theorem excess_draws {m T d : ℕ} (hm : 0 < m) (hT : 0 < T) :
    (T:ℝ) = base m d*exp (excess m T d) := by
  have h1 := base_pos (d:=d) hm
  unfold excess
  rw [exp_log (div_pos (Nat.cast_pos.mpr hT) h1)]
  field_simp

/-- The mass for a degree v of order at least √d. -/
theorem mass_base {m d v : ℕ} {ξ : ℝ} (_hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1/8) (hm : 0 < m) (hd : 0 < d)
    (hv : (9:ℝ)/128*d ≤ (v:ℝ)^2) :
    √((m:ℝ)*V ((1+3*ξ)*log m/(8*(v:ℝ)^2))) ≤ 3*base m d := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd0 : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hL : 0 ≤ log (m:ℝ) := log_natCast_nonneg m
  have hv0 : 0 < (v:ℝ)^2 := lt_of_lt_of_le (by positivity) hv
  have h1 : (1+3*ξ)*log m/(8*(v:ℝ)^2) ≤ 3*(log m/d) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hd0]
    have h2 : (1+3*ξ)*log m*d ≤ 11/8*(log m*d) := by
      have : (1+3*ξ)*(log m*d) ≤ 11/8*(log m*d) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have h3 : log m*(9/128*d) ≤ log m*(v:ℝ)^2 := mul_le_mul_of_nonneg_left hv hL
    have h4 : 0 ≤ log m*d := by positivity
    linarith
  have h2 : V ((1+3*ξ)*log m/(8*(v:ℝ)^2)) ≤ 1+3*(log m/d) :=
    value_upper.trans (max_le (by have : 0 ≤ log m/d := by positivity
                                  linarith) (by linarith))
  have hb := base_pos (d:=d) hm
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h3 : (m:ℝ) ≤ base m d^2 := by
    rw [← sq_sqrt hm0.le]; exact pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right _ _) 2
  have h4 : (m:ℝ)*(log m/d) ≤ base m d^2 := by
    have h5 : 0 ≤ (m:ℝ)*(log m/d) := by positivity
    rw [← sq_sqrt h5]; exact pow_le_pow_left₀ (sqrt_nonneg _) (le_max_left _ _) 2
  calc _ ≤ (m:ℝ)*(1+3*(log m/d)) := mul_le_mul_of_nonneg_left h2 hm0.le
    _ = m+3*(m*(log m/d)) := by ring
    _ ≤ base m d^2+3*base m d^2 := by linarith
    _ ≤ _ := by nlinarith [sq_nonneg (base m d)]

/-- An exponential beats a linear factor. -/
theorem exp_room {θ : ℝ} (hθ : 0 < θ) (B : ℝ) : ∃ A₀, ∀ A, A₀ ≤ A → B*(1+A) ≤ exp (θ*A) := by
  have h1 : Tendsto (fun x : ℝ => x^1*exp (-x)) atTop (nhds 0) := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun A : ℝ => θ*A) atTop atTop := tendsto_id.const_mul_atTop hθ
  have h3 := (h1.comp h2).eventually (gt_mem_nhds (show 0 < θ/(2*(|B|+1)) by positivity))
  obtain ⟨A₀,h⟩ := eventually_atTop.mp (h3.and (eventually_ge_atTop 1))
  refine ⟨A₀,fun A hA => ?_⟩
  obtain ⟨h4,h5⟩ := h A hA
  simp only [Function.comp_apply,pow_one] at h4
  rw [exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (exp_pos _) (by positivity)] at h4
  have h6 : A*(2*(|B|+1)) ≤ exp (θ*A) := by
    refine le_of_mul_le_mul_left ?_ hθ
    linarith
  have h7 := le_abs_self B
  have h8 : B*(1+A) ≤ |B| *(1+A) := mul_le_mul_of_nonneg_right h7 (by linarith)
  have h9 : 0 ≤ |B| *(A-1) := mul_nonneg (abs_nonneg _) (by linarith)
  linarith

/-- The value for the rounded degree against the value for the exact one. -/
theorem value_degree {ξ L r v : ℝ} (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1/8) (hL : 0 ≤ L) (hr : 0 < r)
    (hv : (1-5*ξ)*r ≤ v) : V ((1+3*ξ)*L/(8*v^2)) ≤ (1+3*ξ)/(1-5*ξ)^2*V (L/(8*r^2)) := by
  have h0 : 0 < 1-5*ξ := by linarith
  have h1 : 0 < (1-5*ξ)*r := by positivity
  refine le_trans (value_mono ?_) (value_scale ?_)
  · calc (1+3*ξ)*L/(8*v^2) ≤ (1+3*ξ)*L/(8*((1-5*ξ)*r)^2) := by gcongr
      _ = _ := by field_simp
  · rw [le_div_iff₀ (by positivity)]
    nlinarith

theorem choice_ratio {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (1+3*(ε/23))/(1-5*(ε/23))^2 ≤ 1+ε := by
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_nonneg hε.le hε.le,mul_nonneg (mul_nonneg hε.le hε.le) hε.le]

theorem reach_facts {d A v : ℝ} (hd : 1 ≤ d) (hA : 2 ≤ A)
    (hv : 3/8*reach d A ≤ v) : d ≤ reach d A^2 ∧ 0 < reach d A ∧ reach d A ≤ d ∧ 9/128*d ≤ v^2 := by
  have hd' : 0 < d := by linarith
  have hr2 : d ≤ reach d A^2 :=
    le_trans (le_min (by nlinarith) (by nlinarith)) (reach_low hd' (by linarith))
  have hr0 : 0 < reach d A := by
    rcases (reach_nonneg hd'.le (show 0 ≤ A by linarith)).eq_or_lt with h2 | h2
    · rw [← h2] at hr2; norm_num at hr2; linarith
    · exact h2
  refine ⟨hr2,hr0,reach_le hd'.le (by linarith),?_⟩
  have h2 := pow_le_pow_left₀ (by positivity) hv 2
  nlinarith

theorem draws_enough {b N Q A ξ M D T : ℝ} (hb : 0 < b) (hN : 0 < N) (hQ : 0 < Q) (hA : 0 ≤ A)
    (hM0 : 0 ≤ M) (hM : M ≤ 3*b) (hD : D ≤ Q*((1+A)*exp ((1-ξ/2)*A))) (hT : T = b*exp A)
    (h : 3*N*Q*(1+A) ≤ exp (ξ/2*A)) : N*(M*D) ≤ T := by
  calc _ ≤ N*(3*b*(Q*((1+A)*exp ((1-ξ/2)*A)))) := by
        refine mul_le_mul_of_nonneg_left ?_ hN.le
        exact (mul_le_mul_of_nonneg_left hD hM0).trans (mul_le_mul_of_nonneg_right hM (by positivity))
    _ = b*(3*N*Q*(1+A)*exp ((1-ξ/2)*A)) := by ring
    _ ≤ b*(exp (ξ/2*A)*exp ((1-ξ/2)*A)) := by gcongr
    _ = T := by rw [← exp_add,hT]; congr 2; ring

/-- The middle ranks when few positions are read. -/
theorem middle_few {ε r : ℝ} {m T d : ℕ} (hm : 0 < m) (hT : 0 < T) (hd : 0 < d) (hr0 : 0 < r)
    (hrd : r ≤ d) (g2 : 1 ≤ log (m:ℝ)) (hε : 0 < ε)
    (g5 : 2+10*log (log (m:ℝ)) ≤ ε^2/8*√(log m)) (h4 : (d:ℝ)^4 ≤ log m) (h : ℕ) :
    Covered T m (perDraw d) (ε*√((m:ℝ)*V (log m/(8*r^2)))) (ranksIn m h ⌈(log (m:ℝ))^10⌉₊) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hL0 : 0 ≤ log (m:ℝ) := by linarith
  refine (head_cover (T:=T) (limit:=perDraw d) hm perDraw_none ⟨0,hT⟩ (perDraw_one hd _)
    ⌈(log (m:ℝ))^10⌉₊).mono ?_ fun r hr => ?_
  · have hc : (⌈(log (m:ℝ))^10⌉₊:ℝ) ≤ 2*(log (m:ℝ))^10 := by
      have h5 : (⌈(log (m:ℝ))^10⌉₊:ℝ) < (log (m:ℝ))^10+1 := Nat.ceil_lt_add_one (by positivity)
      have h6 : (1:ℝ) ≤ (log (m:ℝ))^10 := one_le_pow₀ g2
      linarith
    have h5 : H ⌈(log (m:ℝ))^10⌉₊ ≤ 2+10*log (log m) := by
      have h6 := H_le_log ⌈(log (m:ℝ))^10⌉₊
      have h7 := log_le_log (lt_of_lt_of_le (by positivity) (Nat.le_ceil _)) hc
      rw [log_mul (by norm_num) (by positivity),log_pow] at h7
      have h8 := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
      push_cast at h7
      linarith
    have h6 : √(log (m:ℝ))/8 ≤ V (log m/(8*r^2)) := by
      refine le_trans ?_ (value_ge _)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h7 : r^2 ≤ √(log (m:ℝ)) := by
        refine le_sqrt_of_sq_le ?_
        calc (r^2)^2 = r^4 := by ring
          _ ≤ (d:ℝ)^4 := pow_le_pow_left₀ hr0.le hrd 4
          _ ≤ _ := h4
      have h8 := mul_self_sqrt hL0
      have h9 := mul_le_mul_of_nonneg_left h7 (sqrt_nonneg (log (m:ℝ)))
      linarith
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h0 : 0 ≤ (m:ℝ)*V (log m/(8*r^2)) :=
      mul_nonneg hm0.le (le_trans (by positivity) h6)
    rw [mul_pow,sq_sqrt h0]
    calc (m:ℝ)*H ⌈(log (m:ℝ))^10⌉₊ ≤ m*(ε^2/8*√(log m)) :=
          mul_le_mul_of_nonneg_left (h5.trans g5) hm0.le
      _ = ε^2*(m*(√(log m)/8)) := by ring
      _ ≤ ε^2*(m*V (log m/(8*r^2))) := by gcongr
  · simp only [ranksIn,mem_filter,mem_univ,true_and] at hr ⊢
    exact ⟨Nat.zero_le _,hr.2⟩

/-- The last ranks. -/
theorem last_ranks {ε : ℝ} {m T d : ℕ} (hε : 0 < ε) (hm : 0 < m) (g2 : 1 ≤ log (m:ℝ))
    (hL : 1/ε ≤ log (m:ℝ)) :
    Covered T m (perDraw d) (ε*√m) (ranksIn m ⌈√(m:ℝ)*log m⌉₊ m) := by
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm0
  have hJ : 0 < ⌈√(m:ℝ)*log m⌉₊ := Nat.ceil_pos.mpr (by positivity)
  refine (Covered.uniform_tail (T:=T) (limit:=perDraw d) hm perDraw_none hJ
    fun r hr => (mem_filter.mp hr).2.1).mono ?_ subset_rfl
  have h1 : (m:ℝ)/⌈√(m:ℝ)*log m⌉₊ ≤ m/(√(m:ℝ)*log m) :=
    div_le_div_of_nonneg_left hm0.le (by positivity) (Nat.le_ceil _)
  have h2 : (m:ℝ)/(√(m:ℝ)*log m) = 1/log m*√m := by
    nth_rewrite 1 [← mul_self_sqrt hm0.le]; field_simp
  have h3 : 1/log (m:ℝ) ≤ ε := by
    rw [div_le_iff₀ hε] at hL
    rw [div_le_iff₀ (by linarith)]; linarith
  exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_right h3 hs.le)

theorem root_scale {m c w w' : ℝ} (hm : 0 ≤ m) (hc : 1 ≤ c) (hw : 0 ≤ w) (h : w' ≤ c*w) :
    √(m*w') ≤ c*√(m*w) := by
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt (by positivity)]
  calc _ ≤ m*(c*w) := mul_le_mul_of_nonneg_left h hm
    _ = c*(m*w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

/-- Theorem 6, first upper bound, when d ≤ log m. -/
theorem short_core {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ A₀ : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ T d : ℕ, 0 < d → (d:ℝ) ≤ log m → 0 < T → A₀ ≤ excess m T d →
      earlyDraw m T d ≤ (1+7*ε)*leading m d (excess m T d) := by
  obtain ⟨ξ,hξdef⟩ : ∃ ξ, ξ = ε/23 := ⟨_,rfl⟩
  have hξ : 0 < ξ := by rw [hξdef]; positivity
  have hξ1 : ξ ≤ 1/8 := by rw [hξdef]; linarith
  obtain ⟨H₀,hH0,hmid⟩ := middle_small hε
  obtain ⟨D,Q,A₁,hQ,hA1,hpc⟩ := probe_choice hξ hξ1 H₀
  obtain ⟨N,hN,hdeep⟩ := deep_upper hξ (by linarith) hε hε1
  obtain ⟨A₂,hA2⟩ := exp_room (θ:=ξ/2) (by positivity) (3*N*Q)
  refine ⟨max A₁ A₂,?_⟩
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmid,hdeep,middle_growth (ε^2/8) (by positivity),hL.eventually_ge_atTop (1/ε),
    hL.eventually_gt_atTop ((D:ℝ)^4)] with m hmid hdeep hg hLε hLD
  obtain ⟨g1,g2,_,_,g5⟩ := hg
  intro T d hd hdL hT hA
  have hm : 0 < m := by omega
  have hTe := excess_draws (d:=d) hm hT
  generalize excess m T d = A at *
  obtain ⟨h,u,n,v,C,hu,hv0,hvn,hsum,hC,hb,hdem,hrv,hhead⟩ := hpc d A hd ((le_max_left _ _).trans hA)
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hA2' : 2 ≤ A := hA1.trans ((le_max_left _ _).trans hA)
  have hA0 : 0 ≤ A := by linarith
  have hbase := base_pos (d:=d) hm
  have hT1 : √(m:ℝ) ≤ T := by
    rw [hTe]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right hbase.le (one_le_exp hA0))
  have hT2 : 2 ≤ T := by
    have h4 : (2:ℝ) ≤ √m := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by exact_mod_cast g1)
    exact_mod_cast h4.trans hT1
  have hr00 := reach_nonneg (Nat.cast_nonneg (α:=ℝ) d) hA0
  obtain ⟨hr2,hr0,hrd,hv2⟩ := reach_facts (d:=d) (A:=A) (v:=v) (by exact_mod_cast hd) hA2'
    ((mul_le_mul_of_nonneg_right (by linarith) hr00).trans hrv)
  have hL0 : 0 ≤ log (m:ℝ) := by linarith
  have c1 := hdeep T d h u n v C hu hv0 hvn hsum.le (by rw [hsum]; exact hdL) hC hb
    (draws_enough hbase hN hQ hA0 (sqrt_nonneg _) (mass_base hξ.le hξ1 hm hd hv2) hdem hTe
      (hA2 A ((le_max_right _ _).trans hA)))
  have hV := value_lower (L:=log m/(8*(reach d A)^2)) (by positivity)
  have hsl : √(m:ℝ) ≤ 2*√((m:ℝ)*V (log m/(8*(reach d A)^2))) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith
  have hmass : √((m:ℝ)*V ((1+3*ξ)*log m/(8*(v:ℝ)^2))) ≤
      (1+ε)*√((m:ℝ)*V (log m/(8*(reach d A)^2))) := by
    refine root_scale hm0.le (by linarith) (by linarith)
      ((value_degree hξ.le hξ1 hL0 hr0 hrv).trans (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    rw [hξdef]; exact choice_ratio hε hε1
  have c2 : Covered T m (perDraw d) (2*ε*√((m:ℝ)*V (log m/(8*(reach d A)^2))))
      (ranksIn m h ⌈(log (m:ℝ))^10⌉₊) := by
    rcases le_or_gt (log (m:ℝ)) ((d:ℝ)^4) with h4 | h4
    · have hDd : D ≤ d := by
        have h6 := lt_of_pow_lt_pow_left₀ 4 (Nat.cast_nonneg d) (hLD.trans_le h4)
        exact_mod_cast h6.le
      refine (hmid T d h hT2 hT1 (hhead hDd) hd h4).mono ?_ subset_rfl
      calc ε*√(m:ℝ) ≤ ε*_ := mul_le_mul_of_nonneg_left hsl hε.le
        _ = _ := by ring
    · refine (middle_few hm hT hd hr0 hrd g2 hε g5 h4.le h).mono ?_ subset_rfl
      exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  have c3 : Covered T m (perDraw d) (2*ε*√((m:ℝ)*V (log m/(8*(reach d A)^2))))
      (ranksIn m ⌈√(m:ℝ)*log m⌉₊ m) := by
    refine (last_ranks hε hm g2 hLε).mono ?_ subset_rfl
    calc ε*√(m:ℝ) ≤ ε*_ := mul_le_mul_of_nonneg_left hsl hε.le
      _ = _ := by ring
  have hall := (c1.add c2 (U:=_) subset_rfl).add c3 (U:=univ) fun r _ => by
    simp only [ranksIn,mem_union,mem_filter,mem_univ,true_and]
    have := r.isLt
    omega
  refine (csInf_le (early_below T m _) (hall.factor hm)).trans ?_
  unfold leading
  have hl0 := sqrt_nonneg ((m:ℝ)*V (log m/(8*(reach d A)^2)))
  generalize √((m:ℝ)*V (log m/(8*(reach d A)^2))) = l₁ at *
  have hε2 : ε^2 ≤ ε := by nlinarith
  calc _ ≤ (2+4*ε)*((1+ε)*l₁)+2*ε*l₁+2*ε*l₁ := by gcongr
    _ = (2+10*ε+4*ε^2)*l₁ := by ring
    _ ≤ (2+12*ε+2*ε)*l₁ := mul_le_mul_of_nonneg_right (by linarith) hl0
    _ = (1+7*ε)*(2*l₁) := by ring

#print axioms JointRanks.Degree.short_core
end JointRanks.Degree
