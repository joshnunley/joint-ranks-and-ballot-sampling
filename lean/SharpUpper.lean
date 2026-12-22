import SharpPlan

/-! Theorem 6, second upper bound: S ≤ (1+ε) 2√(2 m V(ℓ/(16u²))) for u = u_{B'}, and the
equivalent of the lower expression when u/√ℓ stays below 1/√8 in the limit. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real JointRanks.Reading JointRanks.Rare JointRanks.Rankings JointRanks.Hide Filter Topology

/-- The second upper expression of Theorem 6. -/
def reserved (m d : ℕ) (x : ℝ) : ℝ := 2*√((m:ℝ)*(2*V (log m/(16*(reach d x)^2))))

/-- The two arguments of V. -/
theorem value_double {x y : ℝ} (h : x = 2*y) : V x ≤ 2*V y := by
  rw [h]; exact value_scale one_le_two

theorem reserved_lower {m d : ℕ} {x : ℝ} : leading m d x ≤ reserved m d x := by
  unfold leading reserved
  have : V (log m/(8*(reach d x)^2)) ≤ 2*V (log m/(16*(reach d x)^2)) := by
    refine value_double ?_
    rcases eq_or_ne (reach d x) 0 with h | h
    · rw [h]; simp
    · field_simp; ring
  gcongr

/-- The growth used here. -/
theorem fine_growth {ξ κ K : ℝ} (_hξ : 0 < ξ) (hκ : 0 < κ) (hK : 0 ≤ K) : ∀ᶠ m : ℕ in atTop,
    1000 ≤ log (m:ℝ) ∧ (log (m:ℝ))^(⌈K⌉₊+1+60) ≤ exp (log m/100) ∧
      divisor ξ*(1+K*log (log m)) ≤ κ*log m ∧ 1 ≤ log (log (m:ℝ)) := by
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : ∀ᶠ x : ℝ in atTop, x^(⌈K⌉₊+1+60) ≤ exp (x/100) := by
    have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero (⌈K⌉₊+1+60)
    have h2 : Tendsto (fun x : ℝ => x/100) atTop atTop := tendsto_id.atTop_div_const (by norm_num)
    have h3 := (h.comp h2).eventually (gt_mem_nhds (show 0 < 1/100^(⌈K⌉₊+1+60) by positivity))
    filter_upwards [h3] with x hx
    simp only [Function.comp_apply] at hx
    rw [exp_neg,← div_eq_mul_inv,div_pow,div_div,div_lt_div_iff₀ (by positivity) (by positivity)] at hx
    refine le_of_mul_le_mul_right (a:=(100:ℝ)^(⌈K⌉₊+1+60)) ?_ (by positivity)
    linarith
  have hD : 0 < divisor ξ := by linarith [(divisor_large (ξ:=ξ)).1]
  have h2 : ∀ᶠ x : ℝ in atTop, divisor ξ*(1+K*log x) ≤ κ*x := by
    have h := isLittleO_log_id_atTop.bound (show 0 < κ/(2*(divisor ξ*(K+1))) by positivity)
    filter_upwards [h,eventually_ge_atTop (2*divisor ξ/κ),eventually_ge_atTop 1] with x a1 a2 a3
    rw [norm_of_nonneg (log_nonneg a3),id,norm_of_nonneg (by linarith)] at a1
    have hx0 : 0 < x := by linarith
    have a4 : divisor ξ*(K+1)*log x ≤ κ/2*x := by
      calc _ ≤ divisor ξ*(K+1)*(κ/(2*(divisor ξ*(K+1)))*x) := by gcongr
        _ = _ := by field_simp
    rw [div_le_iff₀ hκ] at a2
    have a5 : 0 ≤ divisor ξ*log x := mul_nonneg hD.le (log_nonneg a3)
    linarith
  exact (hL.eventually_ge_atTop 1000).and ((hL.eventually h1).and ((hL.eventually h2).and
    ((tendsto_log_atTop.comp hL).eventually_ge_atTop 1)))

/-- The first and the deep ranks at mass close to 2√(2 m V(ℓ/(16u²))). -/
theorem sharp_deep {ξ κ K : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/16) (hκ : 0 < κ) (hκ1 : κ ≤ 1/2)
    (hK : 0 ≤ K) : ∃ A₀ : ℝ, 2 ≤ A₀ ∧ ∀ᶠ m : ℕ in atTop, ∀ T d : ℕ, 2/ξ^2 ≤ d → (d:ℝ) ≤ log m →
      0 < T → A₀ ≤ excess m T d → excess m T d ≤ K*log (log m) → ∃ (h : ℕ) (v : ℝ), ξ*d/2 ≤ h ∧
        (1-6*ξ)*reach d (excess m T d+min (excess m T d) (log (log m))) ≤ v ∧
        Covered T m (perDraw d) ((2+40*κ)*√((m:ℝ)*(2*V ((1+3*ξ)*(log m/2)/(8*v^2)))))
          (ranksIn m 0 h ∪ ranksIn m ⌈(log (m:ℝ))^10⌉₊ ⌈√(m:ℝ)*log m⌉₊) := by
  obtain ⟨A₁,hA1⟩ := exp_room (θ:=ξ/2/50) (by positivity) (2*divisor ξ/κ)
  refine ⟨max 2 A₁,le_max_left _ _,?_⟩
  filter_upwards [growth ξ ξ hξ hξ,fine_growth hξ hκ hK,eventually_gt_atTop 0] with m hg hf hm
  obtain ⟨g1,g2,g3,g4,g5,g6,_⟩ := hg
  obtain ⟨f1,f2,f3,f4⟩ := hf
  intro T d hd hdL hT hA hAK
  have : NeZero m := ⟨hm.ne'⟩
  have hTe := excess_draws (d:=d) hm hT
  generalize excess m T d = A at *
  have hA2 : 2 ≤ A := (le_max_left _ _).trans hA
  have hd' : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
  have hl0 : 0 < log (m:ℝ) := by linarith
  have hmin1 := min_le_left A (log (log (m:ℝ)))
  have hmin2 := min_le_right A (log (log (m:ℝ)))
  have hmin3 : 0 ≤ min A (log (log (m:ℝ))) := le_min (by linarith) (by linarith)
  generalize min A (log (log (m:ℝ))) = o at *
  obtain ⟨w,n,n₀,q,c1,c2,c2',c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13⟩ :=
    even_choice (B:=A+o) hξ hξ1 (by linarith) hd
  have c1' : w+w+n = d := by omega
  obtain ⟨_,_,_,hv2⟩ := reach_facts (d:=d) (A:=A+o) (v:=((2*q:ℕ):ℝ))
    (by exact_mod_cast Nat.cast_pos.mp hd') (by linarith)
    ((mul_le_mul_of_nonneg_right (by linarith) (reach_nonneg hd'.le (by linarith))).trans c6)
  have hw : 0 < w := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) c2)
  obtain ⟨D,e1,e2,e3,hc0,hratio,hbJ,hbL,hd1,hd2⟩ := plan_large (h:=w) (u:=w) (n:=n) (v:=2*q) hξ
    (by linarith) hw (by omega) (by omega) (by rw [c1']; exact hdL) g1 g2 g3 g4 g5 g6
  have hcut : (log (m:ℝ))^10 ≤ D.cut 0 := by rw [hc0]; exact Nat.le_ceil _
  obtain ⟨k1,_⟩ := divisor_large (ξ:=ξ)
  have hD0 : 0 < divisor ξ*(1+A) := by positivity
  have hal : 1 ≤ κ/(divisor ξ*(1+A))*log m := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hD0,one_mul]
    refine le_trans ?_ f3
    gcongr
  have hroom : 10000*exp (-(ξ/2*A)) ≤ (κ/(divisor ξ*(1+A)))^50 := by
    refine power_room (by positivity) (le_trans (le_of_eq ?_) (hA1 A ((le_max_right _ _).trans hA)))
    field_simp
  have hexp : exp A*log m ≤ (log (m:ℝ))^(⌈K⌉₊+1) := by
    rw [pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ hl0.le
    rw [← exp_log hl0,← exp_nat_mul]
    refine exp_le_exp.mpr (hAK.trans ?_)
    gcongr
    exact Nat.le_ceil K
  subst e3
  obtain ⟨Z,z1,z2,fine⟩ := fine_plan (T:=T) (d:=d) (p:=⌈K⌉₊+1) (q:=q) (n₀:=n₀) D (B:=A+o) hξ hξ1 hκ hκ1
    hA2 (by linarith) (by linarith) (by linarith) (by rw [e1,e2]; exact c1') hd' (by rw [e2]; exact c2)
    c3 c4 c5 hv2 c7 c8 c9 c10 c11 c12 c13 hdL hratio hbL hd1 hd2 hcut g3 f1 f2 rfl hal hroom hexp hTe
  refine ⟨w,((2*q:ℕ):ℝ),c2,c6,?_⟩
  have hcov := fine.cover
  rw [e1,hc0] at hcov
  refine hcov.mono ?_ (union_subset_union_right fun r hr => ?_)
  · refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (by linarith)
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (value_mono ?_) two_pos.le)
      (Nat.cast_nonneg m)
    refine (div_le_div_of_nonneg_right hd1 two_pos.le).trans (le_of_eq ?_)
    ring
  · simp only [ranksIn,mem_filter,mem_univ,true_and] at hr ⊢
    exact ⟨hr.1,hr.2.trans_le hbJ⟩

/-- Theorem 6, second upper bound, for d at least a constant. -/
theorem sharp_long {ε K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K) : ∃ (D₀ : ℕ) (A₀ : ℝ),
    ∀ᶠ m : ℕ in atTop, ∀ T d : ℕ, D₀ ≤ d → (d:ℝ) ≤ log m → 0 < T → A₀ ≤ excess m T d →
      excess m T d ≤ K*log (log m) → earlyDraw m T d ≤
        (1+4*ε)*reserved m d (excess m T d+min (excess m T d) (log (log m))) := by
  obtain ⟨ξ,hξd⟩ : ∃ ξ, ξ = 5*ε/138 := ⟨_,rfl⟩
  have hξ : 0 < ξ := by rw [hξd]; positivity
  have hξ1 : ξ ≤ 1/16 := by rw [hξd]; linarith
  obtain ⟨H₀,hH0,hmid⟩ := middle_small hε
  obtain ⟨A₀,hA0,hdeep⟩ := sharp_deep (κ:=ε/40) hξ hξ1 (by positivity) (by linarith) hK
  refine ⟨max ⌈2/ξ^2⌉₊ ⌈2*H₀/ξ⌉₊,A₀,?_⟩
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hmid,hdeep,middle_growth (ε^2/8) (by positivity),hL.eventually_ge_atTop (1/ε),
    (tendsto_log_atTop.comp hL).eventually_ge_atTop 0] with m hmid hdeep hg hLε hll
  obtain ⟨g1,g2,_,_,g5⟩ := hg
  simp only [Function.comp_apply] at hll
  intro T d hdD hdL hT hA hAK
  have hm : 0 < m := by omega
  have hd1 : 2/ξ^2 ≤ d := Nat.ceil_le.mp ((le_max_left _ _).trans hdD)
  have hd2 : 2*H₀/ξ ≤ d := Nat.ceil_le.mp ((le_max_right _ _).trans hdD)
  have hd' : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd1
  have hd : 0 < d := Nat.cast_pos.mp hd'
  obtain ⟨h,v,h1,h2,c1⟩ := hdeep T d hd1 hdL hT hA hAK
  have hTe := excess_draws (d:=d) hm hT
  generalize excess m T d = A at *
  have hA2 : 2 ≤ A := hA0.trans hA
  have hmin : 0 ≤ min A (log (log (m:ℝ))) := le_min (by linarith) hll
  have hB : 2 ≤ A+min A (log (log (m:ℝ))) := by linarith
  generalize A+min A (log (log (m:ℝ))) = B at *
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hbase := base_pos (d:=d) hm
  have hT1 : √(m:ℝ) ≤ T := by
    rw [hTe]
    exact (le_max_right _ _).trans (le_mul_of_one_le_right hbase.le (one_le_exp (by linarith)))
  have hT2 : 2 ≤ T := by
    have h4 : (2:ℝ) ≤ √m := by
      rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by exact_mod_cast g1)
    exact_mod_cast h4.trans hT1
  have hr0 : 0 < reach d B := reach_pos hd' (by linarith)
  have hrd : reach d B ≤ d := reach_le hd'.le (by linarith)
  have hL0 : 0 ≤ log (m:ℝ) := by linarith
  have hhead : H₀ ≤ h := by
    rw [div_le_iff₀ hξ] at hd2
    have : (H₀:ℝ) ≤ h := by linarith
    exact_mod_cast this
  have hV := value_lower (L:=log m/(16*(reach d B)^2)) (by positivity)
  have hVV : V (log m/(8*(reach d B)^2)) ≤ 2*V (log m/(16*(reach d B)^2)) :=
    value_double (by field_simp; norm_num)
  have hsl : √(m:ℝ) ≤ 2*√((m:ℝ)*(2*V (log m/(16*(reach d B)^2)))) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    nlinarith
  have hmass : √((m:ℝ)*(2*V ((1+3*ξ)*(log m/2)/(8*v^2)))) ≤
      (1+ε)*√((m:ℝ)*(2*V (log m/(16*(reach d B)^2)))) := by
    refine root_scale hm0.le (by linarith) (by linarith) ?_
    have e1 := value_degree (ξ:=ε/23) (L:=log m/2) (r:=reach d B) (v:=v) (by positivity) (by linarith)
      (by positivity) hr0 (by rw [show 5*(ε/23) = 6*ξ by rw [hξd]; ring]; exact h2)
    have e2 : V ((1+3*ξ)*(log m/2)/(8*v^2)) ≤ V ((1+3*(ε/23))*(log m/2)/(8*v^2)) := by
      refine value_mono ?_
      gcongr
      rw [hξd]; linarith
    have e3 : log m/2/(8*(reach d B)^2) = log m/(16*(reach d B)^2) := by
      rw [div_div]; congr 1; ring
    rw [e3] at e1
    have e4 := (e2.trans e1).trans (mul_le_mul_of_nonneg_right (choice_ratio hε hε1) (by linarith))
    linarith
  have c2 : Covered T m (perDraw d) (2*ε*√((m:ℝ)*(2*V (log m/(16*(reach d B)^2)))))
      (ranksIn m h ⌈(log (m:ℝ))^10⌉₊) := by
    rcases le_or_gt (log (m:ℝ)) ((d:ℝ)^4) with h4 | h4
    · refine (hmid T d h hT2 hT1 hhead hd h4).mono ?_ subset_rfl
      calc ε*√(m:ℝ) ≤ ε*_ := mul_le_mul_of_nonneg_left hsl hε.le
        _ = _ := by ring
    · refine (middle_few hm hT hd hr0 hrd g2 hε g5 h4.le h).mono ?_ subset_rfl
      calc _ ≤ ε*√((m:ℝ)*(2*V (log m/(16*(reach d B)^2)))) := by gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)
  have c3 : Covered T m (perDraw d) (2*ε*√((m:ℝ)*(2*V (log m/(16*(reach d B)^2)))))
      (ranksIn m ⌈√(m:ℝ)*log m⌉₊ m) := by
    refine (last_ranks hε hm g2 hLε).mono ?_ subset_rfl
    calc ε*√(m:ℝ) ≤ ε*_ := mul_le_mul_of_nonneg_left hsl hε.le
      _ = _ := by ring
  have hall := (c1.add c2 (U:=_) subset_rfl).add c3 (U:=univ) fun r _ => by
    simp only [ranksIn,mem_union,mem_filter,mem_univ,true_and]
    have := r.isLt
    omega
  refine (csInf_le (early_below T m _) (hall.factor hm)).trans ?_
  unfold reserved
  have hl0 := sqrt_nonneg ((m:ℝ)*(2*V (log m/(16*(reach d B)^2))))
  generalize √((m:ℝ)*(2*V (log m/(16*(reach d B)^2)))) = l₁ at *
  have hε2 : ε^2 ≤ ε := by nlinarith
  calc _ ≤ (2+40*(ε/40))*((1+ε)*l₁)+2*ε*l₁+2*ε*l₁ := by gcongr
    _ = (2+7*ε+ε^2)*l₁ := by ring
    _ ≤ (2+7*ε+ε)*l₁ := mul_le_mul_of_nonneg_right (by linarith) hl0
    _ = (1+4*ε)*(2*l₁) := by ring

/-- Theorem 6, second upper bound: S ≤ (1+ε) 2√(2 m V(ℓ/(16u²))) with u = u_{B'}, for
A at most a multiple of log log m. -/
theorem sharp_upper {ε K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K) : ∃ A₀ : ℝ,
    ∀ᶠ m : ℕ in atTop, ∀ T d : ℕ, 0 < d → (d:ℝ) ≤ log m → 0 < T → A₀ ≤ excess m T d →
      excess m T d ≤ K*log (log m) → earlyDraw m T d ≤
        (1+7*ε)*reserved m d (excess m T d+min (excess m T d) (log (log m))) := by
  obtain ⟨D₀,A₁,h1⟩ := sharp_long hε hε1 hK
  obtain ⟨A₂,h2⟩ := short_core hε hε1
  refine ⟨max (max A₁ A₂) (2*D₀),?_⟩
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h1,h2,(tendsto_log_atTop.comp hL).eventually_ge_atTop 0] with m h1 h2 hll
  simp only [Function.comp_apply] at hll
  intro T d hd hdL hT hA hAK
  have hA1 : A₁ ≤ excess m T d := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hA2 : A₂ ≤ excess m T d := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hA3 : 2*(D₀:ℝ) ≤ excess m T d := (le_max_right _ _).trans hA
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rcases le_or_gt D₀ d with h | h
  · refine (h1 T d h hdL hT hA1 hAK).trans ?_
    refine mul_le_mul_of_nonneg_right (by linarith) ?_
    unfold reserved; positivity
  · have hdD : (d:ℝ) ≤ D₀ := Nat.cast_le.mpr h.le
    have h3 : 0 ≤ min (excess m T d) (log (log (m:ℝ))) := le_min (by linarith) hll
    have h4 : leading m d (excess m T d) =
        leading m d (excess m T d+min (excess m T d) (log (log m))) := by
      unfold leading
      rw [reach_full hd' (by linarith),reach_full hd' (by linarith)]
    refine (h2 T d hd hdL hT hA2).trans ?_
    rw [h4]
    exact mul_le_mul_of_nonneg_left reserved_lower (by linarith)

/-- The second expression agrees with the lower one when u²/ℓ is at most about 1/8. -/
theorem reserved_close {m d : ℕ} {x ε : ℝ} (hε : 0 ≤ ε) (hr : 0 < reach d x)
    (h : 8*(reach d x)^2 ≤ (1+ε)*log m) : reserved m d x ≤ (1+ε)*leading m d x := by
  have hl : 0 ≤ log (m:ℝ) := log_natCast_nonneg m
  set y := log m/(8*(reach d x)^2) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : 1 ≤ (1+ε)*y := by rw [hy,← mul_div_assoc,le_div_iff₀ (by positivity)]; linarith
  have h2 : y ≤ (1+ε)*y := le_mul_of_one_le_left hy0 (by linarith)
  have h3 : log m/(16*(reach d x)^2) ≤ (1+ε)*y/2 := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h2 two_pos.le)
    rw [hy]; field_simp; ring
  have h4 := value_mono h3
  rw [value_large (L:=(1+ε)*y/2) (by linarith)] at h4
  have h5 := mul_le_mul_of_nonneg_left (value_ge y) (show 0 ≤ 1+ε by linarith)
  have h6 := root_scale (m:=m) (c:=1+ε) (w:=V y) (w':=2*V (log m/(16*(reach d x)^2)))
    (Nat.cast_nonneg m) (by linarith) (hy0.trans (value_ge y)) (by linarith)
  unfold reserved leading
  rw [← hy]
  linarith

variable {ι : Type} {l : Filter ι} {m T d : ι → ℕ}

/-- Theorem 6: the lower expression D(B') is the sharp equivalent when the upper limit of
u_{B'}/√ℓ is at most 1/√8. -/
theorem sharp_limit (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i) (hT : ∀ᶠ i in l, 0 < T i)
    (hA : Tendsto (fun i => excess (m i) (T i) (d i)) l atTop)
    (hu : ∀ c : ℝ, 1/√8 < c → ∀ᶠ i in l, reach (d i) (excess (m i) (T i) (d i)+
      min (excess (m i) (T i) (d i)) (log (log (m i))))/√(log (m i:ℝ)) ≤ c) {S : ι → ℝ}
    (hS : ∀ᶠ i in l, drawCost (m i) (T i) (d i) ≤ S i ∧ S i ≤ earlyDraw (m i) (T i) (d i)) :
    Tendsto (fun i => S i/leading (m i) (d i) (excess (m i) (T i) (d i)+
      min (excess (m i) (T i) (d i)) (log (log (m i))))) l (𝓝 1) := by
  have hL : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp (real_top hm)
  have hLL : Tendsto (fun i => log (log (m i:ℝ))) l atTop := tendsto_log_atTop.comp hL
  have hm0 := hm.eventually_gt_atTop 0
  refine ratio_one (hm0.mono fun i h => leading_pos h _) (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min (1-c) 1 from lt_min (by linarith) one_pos)
    obtain ⟨A₀,hA0⟩ := sharp_lower h1 (h2.trans_le (min_le_right _ _))
    filter_upwards [hm.eventually hA0,hd,hT,hm0,hA.eventually_ge_atTop A₀,hS] with i a1 a2 a3 a4 a5 a6
    refine le_trans ?_ ((a1 (T i) (d i) a2 a3 a5).trans a6.1)
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (1-c) 1]) (leading_pos a4 _).le
  · obtain ⟨ε,hε,hε1,hεc⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/2 ∧ (1+7*ε)*(1+ε) ≤ c := by
      refine ⟨min ((c-1)/12) (1/2),lt_min (by linarith) (by norm_num),min_le_right _ _,?_⟩
      have h1 := min_le_left ((c-1)/12) (1/2:ℝ)
      have h2 := min_le_right ((c-1)/12) (1/2:ℝ)
      have h3 : 0 < min ((c-1)/12) (1/2:ℝ) := lt_min (by linarith) (by norm_num)
      nlinarith
    obtain ⟨A₁,hA1⟩ := sharp_upper (K:=1/ε) hε (by linarith) (by positivity)
    obtain ⟨A₂,hA2⟩ := short_upper hε (by linarith)
    have hc8 : 1/√8 < √((1+ε)/8) := by
      rw [show 1/√(8:ℝ) = √(1/8) by rw [sqrt_div one_pos.le,sqrt_one]]
      exact sqrt_lt_sqrt (by norm_num) (by linarith)
    filter_upwards [hm.eventually hA1,hm.eventually hA2,hd,hT,hm0,hA.eventually_ge_atTop (max A₁ A₂),
      hA.eventually_ge_atTop 2,hu _ hc8,hL.eventually_ge_atTop 1,hLL.eventually_ge_atTop 0,hS]
      with i a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
    replace a1 := a1 (T i) (d i) a3
    replace a2 := a2 (T i) (d i) a3 a4 ((le_max_right _ _).trans a6)
    refine a11.2.trans ?_
    have hA1' := (le_max_left _ _).trans a6
    have hd' : (0:ℝ) < d i := Nat.cast_pos.mpr a3
    have hd1 : (1:ℝ) ≤ d i := by exact_mod_cast a3
    generalize excess (m i) (T i) (d i) = A at *
    have b1 := min_le_right A (log (log (m i:ℝ)))
    have b2 : 0 ≤ min A (log (log (m i:ℝ))) := le_min (by linarith) a10
    have b3 : 2 ≤ A+min A (log (log (m i:ℝ))) := by linarith
    have b4 : A+min A (log (log (m i:ℝ))) ≤ A+log (log (m i:ℝ)) := by linarith
    generalize A+min A (log (log (m i:ℝ))) = B at *
    have hr0 : 0 < reach (d i) B := reach_pos hd' (by linarith)
    have b5 : 8*(reach (d i) B)^2 ≤ (1+ε)*log (m i) := by
      rw [div_le_iff₀ (sqrt_pos.mpr (by linarith)),← sqrt_mul (by positivity)] at a8
      have h1 := pow_le_pow_left₀ hr0.le a8 2
      rw [sq_sqrt (by have := a9; positivity)] at h1
      linarith
    have b6 : (d i:ℝ) ≤ log (m i) := by
      by_contra hn
      rw [not_le] at hn
      have h1 := reach_low hd' (show 0 ≤ B by linarith)
      have h2 : (d i:ℝ) ≤ min ((d i:ℝ)^2) (d i*B/2) := le_min (by nlinarith) (by nlinarith)
      have h3 : ε*log (m i:ℝ) ≤ 1/2*log (m i) := by gcongr
      linarith
    have b7 := reserved_close hε.le hr0 b5
    have h0 := (leading_pos (d:=d i) a5 B).le
    rcases le_or_gt A (1/ε*log (log (m i:ℝ))) with h | h
    · calc _ ≤ _ := a1 b6 a4 hA1' h
        _ ≤ (1+7*ε)*((1+ε)*leading (m i) (d i) B) := mul_le_mul_of_nonneg_left b7 (by linarith)
        _ = (1+7*ε)*(1+ε)*leading (m i) (d i) B := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hεc h0
    · have h1 : log (log (m i:ℝ)) ≤ ε*A := by
        rw [one_div_mul_eq_div,div_lt_iff₀ hε] at h; linarith
      have h2 : 1/(1+ε)*B ≤ A := by
        rw [one_div_mul_eq_div,div_le_iff₀ (by linarith)]; linarith
      have h3 := leading_antitone (m:=m i) a3 (x:=1/(1+ε)*B) (by positivity) h2
      have h4 := leading_scale (m:=m i) (x:=B) (c:=1/(1+ε)) a3 (by linarith) (by positivity)
        ((div_le_one (by linarith)).mpr (by linarith))
      have h5 : 1/(1+ε) ≤ √(1/(1+ε)) := by
        refine le_sqrt_of_sq_le ?_
        rw [pow_two]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one (by linarith)).mpr (by linarith))
      have h6 := (leading_pos (d:=d i) a5 (1/(1+ε)*B)).le
      have h7 : leading (m i) (d i) (1/(1+ε)*B) ≤ (1+ε)*leading (m i) (d i) B := by
        have h8 := (mul_le_mul_of_nonneg_right h5 h6).trans h4
        rw [one_div_mul_eq_div,div_le_iff₀ (by linarith)] at h8
        linarith
      calc _ ≤ _ := a2
        _ ≤ (1+ε)*((1+ε)*leading (m i) (d i) B) :=
          mul_le_mul_of_nonneg_left (h3.trans h7) (by linarith)
        _ = (1+ε)*(1+ε)*leading (m i) (d i) B := by ring
        _ ≤ (1+7*ε)*(1+ε)*leading (m i) (d i) B := by gcongr; linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right hεc h0

#print axioms JointRanks.Degree.sharp_limit
end JointRanks.Degree
