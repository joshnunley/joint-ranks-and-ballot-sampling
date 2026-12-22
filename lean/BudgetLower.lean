import TreeLimit

/-! Lower bounds for a limit on the total number of reads, and for a limit on the
reads of every draw. -/
noncomputable section
namespace JointRanks.Rare
open Finset Filter Topology Real JointRanks.Reading
variable {ι : Type} {l : Filter ι} {m T N d : ι → ℕ}

/-- The scale of one rare ballot. -/
def scale (m : ℕ) : ℝ := √((m:ℝ)*log m)

theorem group_le {m h : ℕ} (hH : H h ≤ log m) (h1 : 1 ≤ (m:ℝ)*log m) :
    (groupSize m h:ℝ) ≤ 2*scale m := by
  have e1 : √((m:ℝ)*H h) ≤ scale m := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg m))
  have e2 := (Nat.ceil_lt_add_one (sqrt_nonneg ((m:ℝ)*H h))).le
  have e3 : 1 ≤ scale m := one_le_sqrt.mpr h1
  unfold groupSize
  linarith

theorem H_le_field {m h : ℕ} (hh : 0 < h) (h1 : (h:ℝ) ≤ √(m:ℝ)) (h2 : 2 ≤ log m) : H h ≤ log m := by
  have h4 := log_le_log (Nat.cast_pos.mpr hh) h1
  rw [log_sqrt (Nat.cast_nonneg m)] at h4
  linarith [H_le_log h]

/-- The middle range of the total number of reads. -/
theorem budget_middle (hR : Tendsto (fun i => scarcity (m i) (N i)) l atTop)
    (hN : Tendsto (fun i => (N i:ℝ)^2/scale (m i)) l atTop) {c : ℝ} (hc : c < 1) :
    ∀ᶠ i in l, c*√((m i:ℝ)*log (scarcity (m i) (N i))) ≤ readCost (m i) (N i) := by
  have hT := scarcity_draws hR
  have hm := scarcity_field hR
  have hM := real_top hm
  have hlog : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp hM
  let x (i : ι) : ℝ := scarcity (m i) (N i)
  let h (i : ι) : ℕ := ⌊x i⌋₊
  let K (i : ι) : ℕ := groupSize (m i) (h i)
  have hh : Tendsto h l atTop := tendsto_nat_floor_atTop.comp hR
  have hh0 := hh.eventually (eventually_gt_atTop 0)
  have hx0 (i) : 0 ≤ x i := by unfold x scarcity; positivity
  have hle (i) : (h i:ℝ) ≤ x i := Nat.floor_le (hx0 i)
  have hhN : ∀ᶠ i in l, (h i:ℝ)*N i ≤ √(m i:ℝ) := by
    filter_upwards [hT] with i hT
    have hT' : (0:ℝ) < N i := Nat.cast_pos.mpr hT
    have := mul_le_mul_of_nonneg_right (hle i) hT'.le
    unfold x scarcity at this
    rwa [div_mul_cancel₀ _ hT'.ne'] at this
  have hroot : ∀ᶠ i in l, 1 ≤ √(m i:ℝ) ∧ √(m i:ℝ) ≤ K i := by
    filter_upwards [hh0,hM.eventually (eventually_ge_atTop 1)] with i hh h3
    exact ⟨one_le_sqrt.mpr h3,group_root hh⟩
  have hhm : ∀ᶠ i in l, (h i:ℝ) ≤ √(m i:ℝ) := by
    filter_upwards [hhN,hT] with i h1 hT
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hT)).trans h1
  have hKM : ∀ᶠ i in l, (K i:ℝ) ≤ 2*scale (m i) := by
    filter_upwards [hh0,hhm,hlog.eventually (eventually_ge_atTop 2),
      hM.eventually (eventually_ge_atTop 1)] with i hh h1 h2 h3
    exact group_le (H_le_field hh h1 h2) (by nlinarith)
  -- the small quantity
  let ρ (i : ι) : ℝ := (h i:ℝ)^2*K i/m i
  have hρ0 (i) : 0 ≤ ρ i := by unfold ρ; positivity
  have hρ : Tendsto ρ l (𝓝 0) := by
    have hz := (tendsto_inv_atTop_zero.comp hN).const_mul 2
    rw [mul_zero] at hz
    refine squeeze_zero' (Eventually.of_forall hρ0) ?_ hz
    filter_upwards [hhN,hKM,hT,hM.eventually (eventually_gt_atTop 0)] with i h1 h2 hT hm
    have hT' : (0:ℝ) < N i := Nat.cast_pos.mpr hT
    have h3 : ((h i:ℝ)*N i)^2 ≤ m i := by
      calc _ ≤ (√(m i:ℝ))^2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = _ := sq_sqrt hm.le
    unfold ρ
    simp only [Function.comp]
    rw [div_le_iff₀ hm,inv_div]
    calc (h i:ℝ)^2*K i = ((h i:ℝ)*N i)^2*(K i/(N i:ℝ)^2) := by field_simp
      _ ≤ m i*(2*scale (m i)/(N i:ℝ)^2) := by gcongr
      _ = _ := by ring
  have hsρ : Tendsto (fun i => √(ρ i)) l (𝓝 0) := by
    have h1 := (continuous_sqrt.tendsto 0).comp hρ
    rw [sqrt_zero] at h1
    exact h1
  let L (i : ι) : ℕ := ⌊(h i:ℝ)*√((m i:ℝ)*K i)⌋₊
  have hLle (i) : (L i:ℝ) ≤ h i*√((m i:ℝ)*K i) := Nat.floor_le (by positivity)
  have hbig : ∀ᶠ i in l, 1 ≤ (h i:ℝ) ∧ (1:ℝ) ≤ m i ∧ (1:ℝ) ≤ K i := by
    filter_upwards [hh0,hroot,hM.eventually (eventually_ge_atTop 1)] with i hh h1 h2
    exact ⟨by exact_mod_cast hh,h2,h1.1.trans h1.2⟩
  have hLge : ∀ᶠ i in l, (h i:ℝ)*√((m i:ℝ)*K i)/2 ≤ L i := by
    filter_upwards [hbig,hh.eventually (eventually_ge_atTop 2)] with i hb h2
    have h1 := Nat.lt_floor_add_one ((h i:ℝ)*√((m i:ℝ)*K i))
    have h3 : 1 ≤ √((m i:ℝ)*K i) := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hb.2.1 hb.2.2)
    have h4 : (2:ℝ) ≤ h i := by exact_mod_cast h2
    have h5 : 2 ≤ (h i:ℝ)*√((m i:ℝ)*K i) := by nlinarith
    unfold L
    linarith
  have hsK : ∀ᶠ i in l, √(ρ i) = (h i:ℝ)*√((m i:ℝ)*K i)/m i := by
    filter_upwards [hbig] with i hb
    have hm : (0:ℝ) < m i := by linarith [hb.2.1]
    unfold ρ
    rw [show (h i:ℝ)^2*K i/m i = ((h i:ℝ)/m i)^2*((m i:ℝ)*K i) by field_simp,
      sqrt_mul (sq_nonneg _),sqrt_sq (by positivity)]
    ring
  have hL0 : ∀ᶠ i in l, 0 < L i := by
    filter_upwards [hbig,hLge] with i hb h1
    have h3 : 1 ≤ √((m i:ℝ)*K i) := one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hb.2.1 hb.2.2)
    have : (0:ℝ) < L i := lt_of_lt_of_le (by have := hb.1; positivity) h1
    exact_mod_cast this
  have hLm : Tendsto (fun i => (L i:ℝ)/m i) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hsρ
    filter_upwards [hsK] with i h1
    rw [h1]
    exact div_le_div_of_nonneg_right (hLle i) (Nat.cast_nonneg _)
  have hz2 := hsρ.const_mul 2
  rw [mul_zero] at hz2
  have facts : ∀ᶠ i in l, ∃ s g : ℝ, 0 < s ∧ 0 < g ∧ s^2 = m i ∧ g^2 = K i ∧ s ≤ K i ∧
      √(ρ i) = h i*g/s ∧ (h i:ℝ)*(s*g)/2 ≤ L i ∧ 1 ≤ (h i:ℝ) := by
    filter_upwards [hbig,hLge,hsK,hroot] with i hb h1 h2 h3
    have hm : (0:ℝ) < m i := by linarith [hb.2.1]
    have hK : (0:ℝ) < K i := by linarith [hb.2.2]
    refine ⟨√(m i:ℝ),√(K i:ℝ),sqrt_pos.mpr hm,sqrt_pos.mpr hK,sq_sqrt hm.le,sq_sqrt hK.le,h3.2,?_,?_,hb.1⟩
    · rw [h2,sqrt_mul hm.le]
      have := mul_self_sqrt hm.le
      have h0 := sqrt_pos.mpr hm
      rw [div_eq_div_iff hm.ne' h0.ne']
      calc _ = (h i:ℝ)*√(K i)*(√(m i)*√(m i)) := by ring
        _ = _ := by rw [this]
    · rwa [← sqrt_mul hm.le]
  have hKL : Tendsto (fun i => (K i:ℝ)/L i) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hz2
    filter_upwards [facts] with i hf
    obtain ⟨s,g,hs,hg,e1,e2,e3,e4,e5,e6⟩ := hf
    rw [e4,← e2]
    calc g^2/(L i:ℝ) ≤ g^2/((h i:ℝ)*(s*g)/2) := by gcongr
      _ = 2*(g/s)/h i := by field_simp
      _ ≤ 2*(h i*g/s) := by
          rw [div_le_iff₀ (by linarith)]
          have : 0 ≤ g/s := by positivity
          calc 2*(g/s) = 2*(g/s)*(1*1) := by ring
            _ ≤ 2*(g/s)*(h i*h i) := by gcongr
            _ = _ := by ring
  have hcr : Tendsto (fun i => H (h i)*h i*m i/(K i*L i)) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i =>
      div_nonneg (mul_nonneg (mul_nonneg (H_nonneg _) (by positivity)) (by positivity))
        (by positivity)) ?_ hz2
    filter_upwards [facts] with i hf
    obtain ⟨s,g,hs,hg,e1,e2,e3,e4,e5,e6⟩ := hf
    have h1 := group_sq (m i) (h i)
    have h0 : (0:ℝ) < h i := by linarith
    have h2 : H (h i)*h i*m i ≤ h i*(K i:ℝ)^2 := by
      calc _ = h i*((m i:ℝ)*H (h i)) := by ring
        _ ≤ _ := by gcongr
    rw [e4]
    calc _ ≤ h i*(K i:ℝ)^2/(K i*((h i:ℝ)*(s*g)/2)) := by
          have : (0:ℝ) < K i := by rw [← e2]; positivity
          gcongr
      _ = 2*(g/s) := by rw [← e2]; field_simp
      _ ≤ 2*(h i*g/s) := by
          have : 0 ≤ g/s := by positivity
          calc 2*(g/s) = 2*(1*(g/s)) := by ring
            _ ≤ 2*(h i*(g/s)) := by gcongr
            _ = _ := by ring
  have hθ : Tendsto (fun i => (h i:ℝ)*N i/K i) l (𝓝 0) := by
    have h1 : Tendsto (fun i => log ((h i:ℝ)+1)) l atTop :=
      tendsto_log_atTop.comp (tendsto_atTop_add_const_right l 1
        (tendsto_natCast_atTop_atTop.comp hh))
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_
      (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp h1))
    filter_upwards [hhN,hroot,h1.eventually (eventually_gt_atTop 0)] with i h2 h3 h4
    have hs : 0 < √(m i:ℝ) := by linarith [h3.1]
    have hK : (0:ℝ) < K i := hs.trans_le h3.2
    have hl : 0 < √(log ((h i:ℝ)+1)) := sqrt_pos.mpr h4
    simp only [Function.comp]
    rw [div_le_iff₀ hK,← div_eq_inv_mul,le_div_iff₀ hl]
    calc _ ≤ √(m i:ℝ)*√(H (h i)) := by
          have := sqrt_le_sqrt (log_le_H (h i))
          gcongr
      _ = √((m i:ℝ)*H (h i)) := (sqrt_mul (Nat.cast_nonneg _) _).symm
      _ ≤ _ := group_ge _ _
  have hNK : Tendsto (fun i => (N i:ℝ)/K i) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hθ
    filter_upwards [hbig] with i hb
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hb.1)
      (Nat.cast_nonneg _)
  have hNh : Tendsto (fun i => (N i:ℝ)*h i/L i) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hKL
    filter_upwards [hhN,hroot] with i h1 h2
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [mul_comm]; exact h1.trans h2.2
  let p (i : ι) : ℝ := marking ((h i:ℝ)*N i/K i) (h i) (K i)
  let b (i : ι) : ℝ := (N i:ℝ)*((N i:ℝ)-1)*((h i*p i)^2/((L i:ℝ)-K i))
  have hKb : ∀ i, (K i:ℝ)*b i = stale (L i) (K i) (h i) (N i) (p i) := fun i => rfl
  have hKL2 := hKL.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
  have h2KL : ∀ᶠ i in l, 2*(K i:ℝ) ≤ L i := by
    filter_upwards [hKL2,hL0] with i h1 h2
    rw [div_lt_iff₀ (Nat.cast_pos.mpr h2)] at h1
    linarith
  have hb0 : ∀ᶠ i in l, 0 ≤ b i := by
    filter_upwards [h2KL,hT] with i h1 hT
    have hT' : (1:ℝ) ≤ N i := by exact_mod_cast hT
    have : (0:ℝ) ≤ K i := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (div_nonneg (sq_nonneg _) (by linarith))
  have hb : Tendsto (fun i => (K i:ℝ)*b i) l (𝓝 0) := by
    have hz := hsρ.const_mul 4
    rw [mul_zero] at hz
    refine squeeze_zero' (hb0.mono fun i h => mul_nonneg (Nat.cast_nonneg _) h) ?_ hz
    filter_upwards [facts,h2KL,hT,hhN,hθ.eventually (gt_mem_nhds zero_lt_one)]
      with i hf h1 hT h3 h4
    obtain ⟨s,g,hs,hg,e1,e2,e3,e4,e5,e6⟩ := hf
    have hK : (0:ℝ) < K i := by rw [← e2]; positivity
    have h0 : (0:ℝ) < h i := by linarith
    have hL : (0:ℝ) < L i := by linarith
    rw [hKb]
    refine (stale_le (Nat.cast_pos.mp hK) hT h1 (by positivity) h4).trans ?_
    have hs2 : √(m i:ℝ) = s := by rw [← e1]; exact sqrt_sq hs.le
    rw [hs2] at h3
    have h5 : ((N i*h i:ℕ):ℝ) ≤ s := by push_cast; linarith
    rw [e4]
    calc _ ≤ ((h i:ℝ)*s/K i)^2*(2*((K i:ℝ)/((h i:ℝ)*(s*g)/2))) := by gcongr
      _ = 4*(h i*s/(K i*g)) := by field_simp; ring
      _ = 4*(h i*g/s*(s^2/(g^2*K i))) := by field_simp
      _ = 4*(h i*g/s*(s/K i)^2) := by rw [e2]; field_simp
      _ ≤ 4*(h i*g/s*1) := by
          have : (s/K i)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hK).mpr e3)
          gcongr
      _ = _ := by ring
  refine transfer (H':=fun i => H (h i)) (fun i => distortion_nonneg _ _ _) (fun c hc => ?_)
    (fun c hc => ?_) hc
  · refine tree_asymptotic (T:=N) (N:=N) (u:=h) (L:=L) (b:=b) (fun i m => altogether (N i))
      (fun i m => closed_altogether _) (fun i m => by simp [altogether]) (fun i m R hR => hR)
      (fun i => .inl rfl) hm hh hL0 ?_ hLm hKL hcr hNK hθ hNh hb0 hb ?_ hc
    · filter_upwards [hLm.eventually (gt_mem_nhds zero_lt_one),
        hM.eventually (eventually_gt_atTop 0)] with i h1 h2
      rw [div_lt_one h2] at h1
      exact_mod_cast h1.le
    · exact Eventually.of_forall fun i o hs t _ A hA a ha => spoiled_full hs hA ha t
  · filter_upwards [hR.eventually (eventually_ge_atTop 1)] with i h1
    have h2 : 0 ≤ log (scarcity (m i) (N i)) := log_nonneg h1
    calc c*log (scarcity (m i) (N i)) ≤ log (scarcity (m i) (N i)) := by nlinarith
      _ ≤ log ((h i:ℝ)+1) := log_le_log (by linarith) (Nat.lt_floor_add_one _).le
      _ ≤ _ := log_le_H _

#print axioms JointRanks.Rare.budget_middle
end JointRanks.Rare
