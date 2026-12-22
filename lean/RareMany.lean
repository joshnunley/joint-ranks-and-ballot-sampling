import RareSamples

/-! The lower bound for any number of complete ballots of smaller order than the
square root of the number of candidates. -/
noncomputable section
namespace JointRanks.Rare
open Finset Filter Topology Real JointRanks.Reading
variable {ι : Type} {l : Filter ι} {m T : ι → ℕ}

/-- Ratio of the square root of the field to the number of draws. -/
def scarcity (m T : ℕ) : ℝ := √(m:ℝ)/T

theorem scarcity_le {m T : ℕ} (hT : 0 < T) : scarcity m T ≤ √(m:ℝ) :=
  div_le_self (sqrt_nonneg _) (by exact_mod_cast hT)

theorem scarcity_draws (hR : Tendsto (fun i => scarcity (m i) (T i)) l atTop) :
    ∀ᶠ i in l, 0 < T i := by
  filter_upwards [hR.eventually (eventually_gt_atTop 0)] with i hi
  by_contra hn
  have : T i = 0 := by omega
  simp [scarcity,this] at hi

theorem scarcity_field (hR : Tendsto (fun i => scarcity (m i) (T i)) l atTop) :
    Tendsto m l atTop := by
  rw [← tendsto_natCast_atTop_iff (R:=ℝ)]
  refine tendsto_atTop_mono' l ?_ hR
  filter_upwards [scarcity_draws hR,hR.eventually (eventually_ge_atTop 1)] with i hT h1
  have h2 := h1.trans (scarcity_le hT)
  exact (scarcity_le hT).trans (by
    have h3 := mul_self_sqrt (Nat.cast_nonneg (α:=ℝ) (m i))
    nlinarith)

theorem stale_le {L K h T : ℕ} (hK : 0 < K) (hT : 0 < T) (hL : 2*(K:ℝ) ≤ L) {θ : ℝ}
    (h0 : 0 ≤ θ) (h1 : θ < 1) :
    stale L K h T (marking θ h K) ≤ ((h:ℝ)*((T*h:ℕ):ℝ)/K)^2*(2*((K:ℝ)/L)) := by
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hL' : (0:ℝ) < L := by linarith
  have hq : 0 ≤ 1-θ := by linarith
  have h2 : 0 ≤ marking θ h K := by unfold marking; positivity
  have h3 : marking θ h K ≤ h/K := by
    unfold marking
    rw [div_le_div_iff₀ (by positivity) hK']
    have : 0 ≤ (h:ℝ)*h + h*θ*K := by positivity
    nlinarith
  have h4 : (L:ℝ)/2 ≤ (L:ℝ)-K := by linarith
  have h5 : (T:ℝ)*((T:ℝ)-1) ≤ T*T := by nlinarith
  have h6 : (0:ℝ) ≤ (T:ℝ)-1 := by linarith
  have h7 : 0 ≤ ((h:ℝ)*marking θ h K)^2/((L:ℝ)-K) := div_nonneg (sq_nonneg _) (by linarith)
  unfold stale
  calc _ ≤ (K:ℝ)*((T:ℝ)*T*((h*(h/K))^2/((L:ℝ)/2))) := by gcongr
    _ = _ := by push_cast; field_simp

theorem stale_nonneg {L K h T : ℕ} (hT : 0 < T) (hL : (K:ℝ) ≤ L) (p : ℝ) :
    0 ≤ stale L K h T p := by
  have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
  exact mul_nonneg (Nat.cast_nonneg K) (mul_nonneg (mul_nonneg (by linarith) (by linarith))
    (div_nonneg (sq_nonneg _) (by linarith)))

theorem many_lower (hR : Tendsto (fun i => scarcity (m i) (T i)) l atTop) {c : ℝ} (hc : c < 1) :
    ∀ᶠ i in l, c*√((m i:ℝ)*(log (scarcity (m i) (T i))/2)) ≤ sampleCost (m i) (T i) := by
  have hT := scarcity_draws hR
  have hm := scarcity_field hR
  have hM := real_top hm
  have hlog : Tendsto (fun i => log (scarcity (m i) (T i))) l atTop := tendsto_log_atTop.comp hR
  let x (i : ι) : ℝ := scarcity (m i) (T i)
  let h (i : ι) : ℕ := ⌊√(x i)/log (x i)^1⌋₊
  let K (i : ι) : ℕ := groupSize (m i) (h i)
  have hh : Tendsto h l atTop := tendsto_nat_floor_atTop.comp ((root_div_log 1).comp hR)
  have hh0 := hh.eventually (eventually_gt_atTop 0)
  have hle : ∀ᶠ i in l, (h i:ℝ) ≤ √(x i)/log (x i) := by
    filter_upwards [hlog.eventually (eventually_gt_atTop 0),
      hR.eventually (eventually_gt_atTop 0)] with i hi hx
    have hi : 0 < log (x i) := hi
    have h1 := Nat.floor_le (a:=√(x i)/log (x i)^1) (by positivity)
    exact h1.trans (by rw [pow_one])
  have hs : Tendsto (fun i => (h i:ℝ)*log (m i)^2/√(m i)) l (𝓝 0) := by
    have hz := ((log_pow_root 2).comp (tendsto_sqrt_atTop.comp hM)).const_mul 4
    rw [mul_zero] at hz
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hz
    filter_upwards [hle,hlog.eventually (eventually_ge_atTop 1),
      hM.eventually (eventually_gt_atTop 0),hT] with i h1 h2 h3 hT
    have hs0 : 0 < √(m i:ℝ) := sqrt_pos.mpr h3
    have hs1 : 0 < √√(m i:ℝ) := sqrt_pos.mpr hs0
    have h4 : (h i:ℝ) ≤ √√(m i:ℝ) :=
      (h1.trans (div_le_self (sqrt_nonneg _) h2)).trans (sqrt_le_sqrt (scarcity_le hT))
    have hss := mul_self_sqrt hs0.le
    simp only [Function.comp]
    rw [log_sqrt h3.le]
    calc _ ≤ √√(m i:ℝ)*log (m i)^2/√(m i) := by gcongr
      _ = √√(m i:ℝ)*log (m i)^2/(√√(m i:ℝ)*√√(m i:ℝ)) := by rw [hss]
      _ = _ := by field_simp; ring
  obtain ⟨p1,p2,p3,p4,p5⟩ := pool_limits hm hh0 hs
  let θ (i : ι) : ℝ := (h i:ℝ)*((T i*h i:ℕ):ℝ)/K i
  have hθ0 (i) : 0 ≤ θ i := by unfold θ; positivity
  have hK0 : ∀ᶠ i in l, √(m i:ℝ) ≤ K i ∧ 0 < √(m i:ℝ) := by
    filter_upwards [hh0,hM.eventually (eventually_gt_atTop 0)] with i hh h3
    exact ⟨group_root hh,sqrt_pos.mpr h3⟩
  have hinv := tendsto_inv_atTop_zero.comp hlog
  have hθ : Tendsto θ l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall hθ0) ?_ hinv
    filter_upwards [hle,hlog.eventually (eventually_ge_atTop 1),
      hR.eventually (eventually_gt_atTop 0),hT,hK0] with i h1 h2 h3 hT hK
    have h2' : 1 ≤ log (x i) := h2
    have h3' : 0 < x i := h3
    have hT' : (0:ℝ) < T i := Nat.cast_pos.mpr hT
    have hK' : (0:ℝ) < K i := hK.2.trans_le hK.1
    have e1 : (h i:ℝ)*h i ≤ x i/log (x i)^2 := by
      calc (h i:ℝ)*h i ≤ (√(x i)/log (x i))*(√(x i)/log (x i)) := by gcongr
        _ = _ := by rw [div_mul_div_comm,mul_self_sqrt h3'.le,sq]
    have e2 : x i*T i = √(m i:ℝ) := by unfold x scarcity; field_simp
    unfold θ
    rw [div_le_iff₀ hK']
    push_cast
    simp only [Function.comp]
    calc (h i:ℝ)*(T i*h i) = (h i:ℝ)*h i*T i := by ring
      _ ≤ x i/log (x i)^2*T i := by gcongr
      _ = (log (x i)^2)⁻¹*√(m i:ℝ) := by rw [← e2]; field_simp
      _ ≤ (log (x i))⁻¹*K i := by
          have := inv_anti₀ (by linarith) (le_self_pow₀ h2' (n:=2) (by norm_num))
          have := hK.1
          gcongr
  have hThθ : ∀ᶠ i in l, ((T i*h i:ℕ):ℝ)/K i ≤ θ i := by
    filter_upwards [hh0] with i hh
    unfold θ
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hh)
  have hκ0 : Tendsto (fun i => ((T i*h i:ℕ):ℝ)/K i) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun i => by positivity) hThθ hθ
  have hκ : Tendsto (fun i => (1-((T i*h i:ℕ):ℝ)/K i)⁻¹) l (𝓝 1) := by
    have := (hκ0.const_sub 1).inv₀ (by norm_num)
    simpa using this
  let ε (i : ι) : ℝ := stale (poolSize (m i)) (K i) (h i) (T i) (marking (θ i) (h i) (K i))
  have hsizes : ∀ᶠ i in l, h i < K i ∧ h i + K i ≤ poolSize (m i) ∧
      2*(K i:ℝ) ≤ poolSize (m i) ∧ T i*h i < K i := by
    filter_upwards [hK0,hT,hκ0.eventually (gt_mem_nhds zero_lt_one),p1,
      p4.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hK hT h1 h2 h3
    have hK' : (0:ℝ) < K i := hK.2.trans_le hK.1
    rw [div_lt_one hK'] at h1
    have h1 : T i*h i < K i := by exact_mod_cast h1
    have h4 : h i < K i := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hT) h1
    rw [div_lt_iff₀ (Nat.cast_pos.mpr h2)] at h3
    have h3 : (K i:ℝ) < 1/2*poolSize (m i) := h3
    have h5 : (h i:ℝ) < K i := by exact_mod_cast h4
    refine ⟨h4,?_,by linarith,h1⟩
    have : (h i:ℝ)+K i ≤ poolSize (m i) := by linarith
    exact_mod_cast this
  have hKpos : ∀ᶠ i in l, 0 < K i := by
    filter_upwards [hK0] with i hK
    exact Nat.cast_pos.mp (hK.2.trans_le hK.1)
  have hθ1 := hθ.eventually (gt_mem_nhds zero_lt_one)
  have he0 : ∀ᶠ i in l, 0 ≤ ε i := by
    filter_upwards [hsizes,hT] with i hz hT
    have := hz.2.2.1
    have : (0:ℝ) ≤ K i := Nat.cast_nonneg _
    exact stale_nonneg hT (by linarith) _
  have he : Tendsto ε l (𝓝 0) := by
    have hz := (hθ.pow 2).mul (p4.const_mul 2)
    rw [mul_zero,mul_zero] at hz
    refine squeeze_zero' he0 ?_ hz
    filter_upwards [hsizes,hT,hKpos,hθ1] with i hz hT hK h1
    exact stale_le hK hT hz.2.2.1 (hθ0 i) h1
  refine transfer (H':=fun i => H (h i)) (fun i => distortion_nonneg _ _ _) (fun c hc => ?_)
    (fun c hc => hR.eventually (half_log 1 hc)) hc
  refine rare_asymptotic (T:=T) (h:=h) (L:=fun i => poolSize (m i)) (θ:=θ) (ε:=ε)
    (fun _ m => perDraw m) (Eventually.of_forall fun i _ => by simp) hm hh p1 p2
    (Eventually.of_forall fun i => ⟨(h i:ℚ)*((T i*h i:ℕ):ℚ)/K i,by unfold θ; push_cast; rfl⟩)
    (Eventually.of_forall hθ0) hθ hκ he0 he p3 p4 p5 ?_ hc
  filter_upwards [hh0,hsizes,hθ1] with i hh hz h1 o hL ho r
  have hs := marking_sizes hh hz.1 hz.2.1 (hθ0 i) h1
  have hlt : ((T i*h i:ℕ):ℝ)/K i < 1 := by
    rw [div_lt_one (Nat.cast_pos.mpr (by omega))]; exact_mod_cast hz.2.2.2
  exact draws_hyp (inv_nonneg.mpr (by linarith)) hs
    (compared_many hs.p0 hs.p1 hh hz.2.2.2 (marking_balance hh hz.1 (hθ0 i) h1)) r

#print axioms JointRanks.Rare.many_lower
end JointRanks.Rare
