import TreeLimit

/-! Reads so scarce that repeated names cannot be seen. The leading constant is
the one for a single ballot. -/
noncomputable section
namespace JointRanks.Rare
open Finset Filter Topology Real JointRanks.Reading
variable {ι : Type} {l : Filter ι} {m T N d u : ι → ℕ}

/-- Number of first places used when reads are scarce. -/
def scarceRank (m : ℕ) : ℕ := ⌊√(m:ℝ)/log m^4⌋₊

theorem group_log {m h : ℕ} (hh : 0 < h) (h1 : (h:ℝ) ≤ √(m:ℝ)) (h2 : 2 ≤ log m) (h3 : (1:ℝ) ≤ m) :
    (groupSize m h:ℝ) ≤ 2*(√(m:ℝ)*log m) := by
  have hm : (0:ℝ) ≤ m := by linarith
  have h4 := log_le_log (Nat.cast_pos.mpr hh) h1
  rw [log_sqrt hm] at h4
  have hH : H h ≤ log m := by linarith [H_le_log h]
  have hs : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr h3
  have e1 : √((m:ℝ)*H h) ≤ √(m:ℝ)*log m := by
    rw [sqrt_mul hm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact (sqrt_le_sqrt hH).trans (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  have e2 := (Nat.ceil_lt_add_one (sqrt_nonneg ((m:ℝ)*H h))).le
  have e3 : 1 ≤ √(m:ℝ)*log m := by nlinarith
  unfold groupSize
  linarith

/-- Sizes used when reads are scarce. -/
theorem scarce_facts (hm : Tendsto m l atTop) :
    Tendsto (fun i => scarceRank (m i)) l atTop ∧
    Tendsto (fun i => (scarceRank (m i):ℝ)*log (m i)^2/√(m i)) l (𝓝 0) ∧
    ∀ᶠ i in l, 2 ≤ log (m i:ℝ) ∧ 0 < √(m i:ℝ) ∧ 0 < scarceRank (m i) ∧
      √(m i:ℝ)/(2*log (m i)^4) ≤ scarceRank (m i) ∧
      (scarceRank (m i):ℝ) ≤ √(m i:ℝ)/log (m i)^4 ∧
      √(m i:ℝ) ≤ groupSize (m i) (scarceRank (m i)) ∧
      (groupSize (m i) (scarceRank (m i)):ℝ) ≤ 2*(√(m i:ℝ)*log (m i)) ∧
      (m i:ℝ)/(2*log (m i)) ≤ poolSize (m i) := by
  have hR := real_top hm
  have hlog : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp hR
  have hx : Tendsto (fun i => √(m i:ℝ)/log (m i)^4) l atTop := (root_div_log 4).comp hR
  have hh : Tendsto (fun i => scarceRank (m i)) l atTop := tendsto_nat_floor_atTop.comp hx
  have hl2 := hlog.eventually (eventually_ge_atTop 2)
  have hm1 := hR.eventually (eventually_ge_atTop 1)
  have hle : ∀ᶠ i in l, (scarceRank (m i):ℝ) ≤ √(m i:ℝ)/log (m i)^4 := by
    filter_upwards [hl2] with i hi
    exact Nat.floor_le (by positivity)
  refine ⟨hh,?_,?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_
      (tendsto_inv_atTop_zero.comp hlog)
    filter_upwards [hle,hl2,hm1] with i h1 h2 h3
    have hs0 : 0 < √(m i:ℝ) := sqrt_pos.mpr (by linarith)
    have h0 : 0 < log (m i:ℝ) := by linarith
    calc _ ≤ √(m i:ℝ)/log (m i)^4*log (m i)^2/√(m i) := by gcongr
      _ = (log (m i)^2)⁻¹ := by field_simp
      _ ≤ _ := inv_anti₀ h0 (le_self_pow₀ (by linarith) (by norm_num))
  · filter_upwards [hl2,hm1,hh.eventually (eventually_gt_atTop 0),hle,pool_ge hm,
      hx.eventually (eventually_ge_atTop 2)] with i h2 h1 h0 hle hp hx
    have hs0 : 0 < √(m i:ℝ) := sqrt_pos.mpr (by linarith)
    refine ⟨h2,hs0,h0,?_,hle,group_root h0,group_log h0 ?_ h2 h1,hp⟩
    · have h3 := Nat.lt_floor_add_one (√(m i:ℝ)/log (m i)^4)
      have h4 : √(m i:ℝ)/(2*log (m i)^4) = √(m i:ℝ)/log (m i)^4/2 := by field_simp
      rw [h4]
      unfold scarceRank
      linarith
    · exact hle.trans (div_le_self hs0.le (one_le_pow₀ (by linarith)))

/-- A power of the logarithm is smaller than the fourth root. -/
theorem fourth_root (hm : Tendsto m l atTop) (n : ℕ) :
    Tendsto (fun i => log (m i:ℝ)^n/√√(m i:ℝ)) l (𝓝 0) := by
  have h1 := ((log_pow_root n).comp (tendsto_sqrt_atTop.comp (real_top hm))).const_mul ((2:ℝ)^n)
  rw [mul_zero] at h1
  refine h1.congr fun i => ?_
  simp only [Function.comp]
  rw [log_sqrt (Nat.cast_nonneg _),div_pow]
  field_simp

theorem scarce_group (hm : Tendsto m l atTop) {f : ι → ℝ} (h0 : ∀ i, 0 ≤ f i)
    (hf : Tendsto (fun i => f i/√((m i:ℝ)*log (m i))) l (𝓝 0)) :
    Tendsto (fun i => f i/groupSize (m i) (scarceRank (m i))) l (𝓝 0) := by
  have hz := hf.const_mul 2
  rw [mul_zero] at hz
  refine squeeze_zero' (Eventually.of_forall fun i => div_nonneg (h0 i) (Nat.cast_nonneg _)) ?_ hz
  filter_upwards [(real_top hm).eventually (half_log 4 (show (1:ℝ)/2 < 1 by norm_num)),
    (scarce_facts hm).2.2] with i h1 h2
  have hm0 : (0:ℝ) < m i := sqrt_pos.mp h2.2.1
  have hl : 0 < log (m i:ℝ) := by linarith [h2.1]
  have hs : 0 < √((m i:ℝ)*log (m i)) := sqrt_pos.mpr (by positivity)
  have h3 : √((m i:ℝ)*log (m i))/2 ≤ groupSize (m i) (scarceRank (m i)) := by
    refine le_trans ?_ (group_ge _ _)
    refine le_sqrt_of_sq_le ?_
    rw [div_pow,sq_sqrt (by positivity)]
    calc (m i:ℝ)*log (m i)/2^2 = m i*(1/2*(log (m i)/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hm0.le
  calc _ ≤ f i/(√((m i:ℝ)*log (m i))/2) := by gcongr; exact h0 i
    _ = _ := by field_simp

/-- The general form. -/
theorem scarce_lower (lim : ∀ i, ∀ m, Asked (T i) m → Prop)
    (hc : ∀ i m, Closed (lim i m)) (hl : ∀ i m, lim i m fun _ => ∅)
    (hN : ∀ i m R, lim i m R → ∑ j, (R j).card ≤ N i)
    (hu : ∀ i, ∀ m R, lim i m R → ∀ j, (R j).card ≤ u i) (hu1 : ∀ᶠ i in l, 1 ≤ u i)
    (hm : Tendsto m l atTop)
    (hθ : Tendsto (fun i => (u i:ℝ)*N i/√((m i:ℝ)*log (m i))) l (𝓝 0)) {b : ι → ℝ}
    (hb0 : ∀ᶠ i in l, 0 ≤ b i)
    (hb : Tendsto (fun i => (groupSize (m i) (scarceRank (m i)):ℝ)*b i) l (𝓝 0))
    (hsp : ∀ᶠ i in l, ∀ (o : ℕ) (p : ℝ)
      (hs : Sizes (poolSize (m i)) (groupSize (m i) (scarceRank (m i))) (scarceRank (m i)) p),
      p ≤ (scarceRank (m i):ℝ)/groupSize (m i) (scarceRank (m i)) →
      ∀ t : Tree (T i) (poolSize (m i)+o), t.legal (lim i (poolSize (m i)+o)) (fun _ => ∅) →
      ∀ A : Finset (Fin (poolSize (m i))), A.card = groupSize (m i) (scarceRank (m i)) → ∀ a ∈ A,
      fold hs.le (fun S _ => spoiled p (scarceRank (m i)) A a S) t (fun _ => ∅) ≤ b i)
    {c : ℝ} (hc1 : c < 1) :
    ∀ᶠ i in l, c*√((m i:ℝ)*(log (m i)/2)) ≤ distortion (T i) (m i) (lim i (m i)) := by
  obtain ⟨hh,hs,hf⟩ := scarce_facts hm
  have hh0 := hh.eventually (eventually_gt_atTop 0)
  obtain ⟨p1,p2,p3,p4,p5⟩ := pool_limits hm hh0 hs
  have hθ' := scarce_group hm (fun i => by positivity) hθ
  have hNK : Tendsto (fun i => (N i:ℝ)/groupSize (m i) (scarceRank (m i))) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hθ'
    filter_upwards [hu1] with i h1
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by exact_mod_cast h1)) (Nat.cast_nonneg _)
  refine transfer (H':=fun i => H (scarceRank (m i))) (fun i => distortion_nonneg _ _ _)
    (fun c hc2 => ?_) (fun c hc2 => (real_top hm).eventually (half_log 4 hc2)) hc1
  refine tree_asymptotic (T:=T) (N:=N) (u:=u) (L:=fun i => poolSize (m i)) (b:=b) lim hc hl hN
    (fun i => .inr (hu i)) hm hh p1 p2 p3 p4 p5 hNK hθ' ?_ hb0 hb ?_ hc2
  · refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ p5
    filter_upwards [hNK.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),hf,p1,hh0,
      (real_top hm).eventually (eventually_ge_atTop 1)] with i h1 h2 h3 h4 h7
    have hK : (0:ℝ) < groupSize (m i) (scarceRank (m i)) := h2.2.1.trans_le h2.2.2.2.2.2.1
    rw [div_lt_iff₀ hK] at h1
    have hL : (0:ℝ) < poolSize (m i) := Nat.cast_pos.mpr h3
    rw [div_le_div_iff₀ hL (by positivity)]
    have h0 : 0 ≤ (m i:ℝ)*H (scarceRank (m i)) := mul_nonneg (Nat.cast_nonneg _) (H_nonneg _)
    have h5 : (groupSize (m i) (scarceRank (m i)):ℝ) ≤ 2*√((m i:ℝ)*H (scarceRank (m i))) := by
      have e1 := (Nat.ceil_lt_add_one (sqrt_nonneg ((m i:ℝ)*H (scarceRank (m i))))).le
      have e2 : 1 ≤ √((m i:ℝ)*H (scarceRank (m i))) :=
        one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le h7 (one_le_H h4))
      unfold groupSize
      linarith
    have h6 : (N i:ℝ)*groupSize (m i) (scarceRank (m i)) ≤ m i*H (scarceRank (m i)) := by
      have e1 := pow_le_pow_left₀ hK.le h5 2
      rw [mul_pow,sq_sqrt h0] at e1
      nlinarith
    calc _ = (N i:ℝ)*groupSize (m i) (scarceRank (m i))*(scarceRank (m i)*poolSize (m i)) := by ring
      _ ≤ m i*H (scarceRank (m i))*(scarceRank (m i)*poolSize (m i)) := by gcongr
      _ = _ := by ring
  · filter_upwards [hsp] with i hsp o hz t ht A hA a ha
    refine hsp o _ hz ?_ t ht A hA a ha
    have h1 : (0:ℝ) < scarceRank (m i) := Nat.cast_pos.mpr hz.pos
    have h2 : (0:ℝ) < groupSize (m i) (scarceRank (m i)) :=
      Nat.cast_pos.mpr (hz.pos.trans hz.small)
    unfold marking
    rw [div_le_div_iff₀ (by positivity) h2]
    have : 0 ≤ (scarceRank (m i):ℝ)*scarceRank (m i) +
      scarceRank (m i)*((u i:ℝ)*N i/groupSize (m i) (scarceRank (m i)))*
        groupSize (m i) (scarceRank (m i)) := by positivity
    nlinarith

/-- So few reads in total that names seen twice are rare. -/
theorem budget_low (hm : Tendsto m l atTop) (hN1 : ∀ᶠ i in l, 1 ≤ N i)
    (hN : Tendsto (fun i => (N i:ℝ)^2/√((m i:ℝ)*log (m i))) l (𝓝 0)) {c : ℝ} (hc : c < 1) :
    ∀ᶠ i in l, c*√((m i:ℝ)*(log (m i)/2)) ≤ readCost (m i) (N i) := by
  obtain ⟨hh,hs,hf⟩ := scarce_facts hm
  have hh0 := hh.eventually (eventually_gt_atTop 0)
  obtain ⟨p1,p2,p3,p4,p5⟩ := pool_limits hm hh0 hs
  have hg := scarce_group hm (fun i => by positivity) hN
  let h (i : ι) : ℕ := scarceRank (m i)
  let K (i : ι) : ℕ := groupSize (m i) (h i)
  let L (i : ι) : ℕ := poolSize (m i)
  let b (i : ι) : ℝ := (N i:ℝ)^2*(1/((h i:ℝ)-N i)*(N i*(1/((L i:ℝ)-K i-N i))))
  have facts : ∀ᶠ i in l, ∃ s ℓ : ℝ, 0 < s ∧ 2 ≤ ℓ ∧ (N i:ℝ) ≤ 2*s*ℓ ∧ (K i:ℝ) ≤ 2*(s^2*ℓ) ∧
      s^2/(2*ℓ^4) ≤ h i ∧ s^4/(2*ℓ) ≤ L i ∧ (N i:ℝ) ≤ h i/2 ∧ (K i:ℝ)+N i ≤ L i/2 ∧
      ℓ^9/s = log (m i:ℝ)^9/√√(m i:ℝ) := by
    filter_upwards [hf,hg.eventually (gt_mem_nhds zero_lt_one),hN1,p1,
      p4.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)),
      (fourth_root hm 5).eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num))]
      with i h1 h2 h3 h4 h5 h6
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := h1
    have hK : (0:ℝ) < K i := a2.trans_le a6
    have hL : (0:ℝ) < L i := Nat.cast_pos.mpr h4
    have hs : 0 < √√(m i:ℝ) := sqrt_pos.mpr a2
    have hss : √√(m i:ℝ)^2 = √(m i:ℝ) := sq_sqrt a2.le
    have hsss : √√(m i:ℝ)^4 = m i := by
      rw [show √√(m i:ℝ)^4 = (√√(m i:ℝ)^2)^2 by ring,hss,sq_sqrt (Nat.cast_nonneg _)]
    have h2 : (N i:ℝ)^2 < K i := (div_lt_one hK).mp h2
    have h5 : (K i:ℝ) < 1/4*L i := (div_lt_iff₀ hL).mp h5
    have hN1 : (1:ℝ) ≤ N i := by exact_mod_cast h3
    have b1 : (N i:ℝ) ≤ 2*√√(m i:ℝ)*log (m i) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (N i:ℝ)^2 ≤ K i := h2.le
        _ ≤ 2*(√√(m i:ℝ)^2*log (m i)) := by rw [hss]; exact a7
        _ ≤ 2*(√√(m i:ℝ)^2*(log (m i)*log (m i))) := by gcongr; nlinarith
        _ ≤ _ := by nlinarith [sq_nonneg (√√(m i:ℝ)*log (m i))]
    refine ⟨√√(m i:ℝ),log (m i:ℝ),hs,a1,b1,by rw [hss]; exact a7,by rw [hss]; exact a4,
      by rw [hsss]; exact a8,?_,by nlinarith,rfl⟩
    have h6 := (div_lt_iff₀ hs).mp h6
    have hl : 0 < log (m i:ℝ) := by linarith
    refine b1.trans ?_
    have : 2*√√(m i:ℝ)*log (m i) ≤ √(m i:ℝ)/(2*log (m i)^4)/2 := by
      have hq : √(m i:ℝ)/(2*log (m i)^4)/2 = √√(m i:ℝ)^2/(2*log (m i)^4)/2 := by rw [hss]
      rw [hq,div_div,le_div_iff₀ (by positivity)]
      calc _ = 8*√√(m i:ℝ)*log (m i)^5 := by ring
        _ ≤ 8*√√(m i:ℝ)*(1/8*√√(m i:ℝ)) := by gcongr
        _ = _ := by ring
    linarith
  have hb0 : ∀ᶠ i in l, 0 ≤ b i := by
    filter_upwards [facts] with i hf
    obtain ⟨s,ℓ,a1,a2,a3,a4,a5,a6,a7,a8,_⟩ := hf
    have : (0:ℝ) ≤ N i := Nat.cast_nonneg _
    have : (0:ℝ) ≤ h i := Nat.cast_nonneg _
    have : (0:ℝ) ≤ L i := Nat.cast_nonneg _
    have e1 : 0 ≤ (h i:ℝ)-N i := by linarith
    have e2 : 0 ≤ (L i:ℝ)-K i-N i := by linarith
    unfold b
    positivity
  refine scarce_lower (T:=N) (N:=N) (u:=N) (b:=b) (fun i m => altogether (N i))
    (fun i m => closed_altogether _) (fun i m => by simp [altogether]) (fun i m R hR => hR)
    (fun i m R hR j => (single_le_sum (f:=fun j => (R j).card) (fun _ _ => Nat.zero_le _)
      (mem_univ j)).trans hR) hN1 hm (by simpa only [sq] using hN) hb0 ?_ ?_ hc
  · have hz := (fourth_root hm 9).const_mul 256
    rw [mul_zero] at hz
    refine squeeze_zero' (hb0.mono fun i h => mul_nonneg (Nat.cast_nonneg _) h) ?_ hz
    filter_upwards [facts] with i hf
    obtain ⟨s,ℓ,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := hf
    have hl : 0 < ℓ := by linarith
    have hh : (0:ℝ) < h i := lt_of_lt_of_le (by positivity) a5
    have hL : (0:ℝ) < L i := lt_of_lt_of_le (by positivity) a6
    have e1 : (h i:ℝ)/2 ≤ (h i:ℝ)-N i := by linarith
    have e2 : (L i:ℝ)/2 ≤ (L i:ℝ)-K i-N i := by linarith
    have e3 : 0 ≤ (L i:ℝ)-K i-N i := by linarith
    rw [← a9]
    calc (K i:ℝ)*b i ≤ K i*((N i:ℝ)^2*(1/((h i:ℝ)/2)*(N i*(1/((L i:ℝ)/2))))) := by
          unfold b; gcongr
      _ = 4*(K i*(N i:ℝ)^3)/(h i*L i) := by field_simp; ring
      _ ≤ 4*(2*(s^2*ℓ)*(2*s*ℓ)^3)/(s^2/(2*ℓ^4)*(s^4/(2*ℓ))) := by gcongr
      _ = 256*(ℓ^9/s) := by field_simp; ring
  · filter_upwards [facts] with i hf o p hz _ t ht A hA a ha
    obtain ⟨s,ℓ,a1,a2,a3,a4,a5,a6,a7,a8,_⟩ := hf
    have hl : 0 < ℓ := by linarith
    have hh : (0:ℝ) < h i := lt_of_lt_of_le (by positivity) a5
    have hL : (0:ℝ) < L i := lt_of_lt_of_le (by positivity) a6
    refine spoiled_total hz hA ha (by exact_mod_cast (by linarith : (N i:ℝ) < h i)) ?_
      (closed_altogether _) (fun R hR => hR) t ht
    exact_mod_cast (by linarith : (K i:ℝ)+N i < L i)

/-- So few positions on every ballot that names seen twice are rare. -/
theorem draws_low (hm : Tendsto m l atTop) (hT : ∀ᶠ i in l, 1 ≤ T i) (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hN : Tendsto (fun i => (T i:ℝ)*(d i:ℝ)^2/√((m i:ℝ)*log (m i))) l (𝓝 0)) {c : ℝ}
    (hc : c < 1) :
    ∀ᶠ i in l, c*√((m i:ℝ)*(log (m i)/2)) ≤ drawCost (m i) (T i) (d i) := by
  obtain ⟨hh,hs,hf⟩ := scarce_facts hm
  have hh0 := hh.eventually (eventually_gt_atTop 0)
  obtain ⟨p1,p2,p3,p4,p5⟩ := pool_limits hm hh0 hs
  have hg := scarce_group hm (fun i => by positivity) hN
  let h (i : ι) : ℕ := scarceRank (m i)
  let K (i : ι) : ℕ := groupSize (m i) (h i)
  let L (i : ι) : ℕ := poolSize (m i)
  let v (i : ι) : ℝ := ((2*d i:ℕ):ℝ)^2*(1/((h i:ℝ)-(2*d i:ℕ))*((2*d i:ℕ)*(1/((L i:ℝ)-K i-(2*d i:ℕ)))))
  let b (i : ι) : ℝ := (T i:ℝ)^2*(((h i:ℝ)/K i)^2*v i)
  have facts : ∀ᶠ i in l, ∃ s ℓ : ℝ, 0 < s ∧ 2 ≤ ℓ ∧ (0:ℝ) < K i ∧ (K i:ℝ) ≤ 2*(s^2*ℓ) ∧
      s^2/(2*ℓ^4) ≤ h i ∧ (h i:ℝ) ≤ s^2/ℓ^4 ∧ s^4/(2*ℓ) ≤ L i ∧ ((2*d i:ℕ):ℝ) ≤ h i/2 ∧
      (K i:ℝ)+(2*d i:ℕ) ≤ L i/2 ∧ (T i:ℝ)*(d i:ℝ)^2 ≤ K i ∧ ℓ = log (m i:ℝ) := by
    filter_upwards [hf,hg.eventually (gt_mem_nhds zero_lt_one),hT,p1,
      p4.eventually (gt_mem_nhds (show (0:ℝ) < 1/8 by norm_num)),
      (fourth_root hm 5).eventually (gt_mem_nhds (show (0:ℝ) < 1/16 by norm_num)),hd]
      with i h1 h2 h3 h4 h5 h6 hd
    obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8⟩ := h1
    have hK : (0:ℝ) < K i := a2.trans_le a6
    have hL : (0:ℝ) < L i := Nat.cast_pos.mpr h4
    have hs : 0 < √√(m i:ℝ) := sqrt_pos.mpr a2
    have hss : √√(m i:ℝ)^2 = √(m i:ℝ) := sq_sqrt a2.le
    have hsss : √√(m i:ℝ)^4 = m i := by
      rw [show √√(m i:ℝ)^4 = (√√(m i:ℝ)^2)^2 by ring,hss,sq_sqrt (Nat.cast_nonneg _)]
    have h2 : (T i:ℝ)*(d i:ℝ)^2 < K i := (div_lt_one hK).mp h2
    have h5 : (K i:ℝ) < 1/8*L i := (div_lt_iff₀ hL).mp h5
    have hT1 : (1:ℝ) ≤ T i := by exact_mod_cast h3
    have hd1 : (1:ℝ) ≤ d i := by exact_mod_cast hd
    have h7 : (d i:ℝ)^2 ≤ K i := (le_mul_of_one_le_left (sq_nonneg _) hT1).trans h2.le
    have b1 : (d i:ℝ) ≤ 2*√√(m i:ℝ)*log (m i) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc (d i:ℝ)^2 ≤ K i := h7
        _ ≤ 2*(√√(m i:ℝ)^2*log (m i)) := by rw [hss]; exact a7
        _ ≤ 2*(√√(m i:ℝ)^2*(log (m i)*log (m i))) := by gcongr; nlinarith
        _ ≤ _ := by nlinarith [sq_nonneg (√√(m i:ℝ)*log (m i))]
    refine ⟨√√(m i:ℝ),log (m i:ℝ),hs,a1,hK,by rw [hss]; exact a7,by rw [hss]; exact a4,
      by rw [hss]; exact a5,by rw [hsss]; exact a8,?_,by push_cast; nlinarith,h2.le,rfl⟩
    have h6 := (div_lt_iff₀ hs).mp h6
    have hl : 0 < log (m i:ℝ) := by linarith
    have : 2*(2*√√(m i:ℝ)*log (m i)) ≤ √(m i:ℝ)/(2*log (m i)^4)/2 := by
      have hq : √(m i:ℝ)/(2*log (m i)^4)/2 = √√(m i:ℝ)^2/(2*log (m i)^4)/2 := by rw [hss]
      rw [hq,div_div,le_div_iff₀ (by positivity)]
      calc _ = 16*√√(m i:ℝ)*log (m i)^5 := by ring
        _ ≤ 16*√√(m i:ℝ)*(1/16*√√(m i:ℝ)) := by gcongr
        _ = _ := by ring
    push_cast
    linarith
  have hb0 : ∀ᶠ i in l, 0 ≤ b i := by
    filter_upwards [facts] with i hf
    obtain ⟨s,ℓ,a1,a2,a0,a3,a4,a5,a6,a7,a8,_⟩ := hf
    have : (0:ℝ) ≤ (2*d i:ℕ) := Nat.cast_nonneg _
    have : (0:ℝ) ≤ h i := Nat.cast_nonneg _
    have : (0:ℝ) ≤ L i := Nat.cast_nonneg _
    have e1 : 0 ≤ (h i:ℝ)-(2*d i:ℕ) := by linarith
    have e2 : 0 ≤ (L i:ℝ)-K i-(2*d i:ℕ) := by linarith
    unfold b v
    positivity
  refine scarce_lower (T:=T) (N:=fun i => T i*d i) (u:=d) (b:=b) (fun i m => perDraw (d i))
    (fun i m => closed_perDraw _) (fun i m => by simp [perDraw]) (fun i m R hR => ?_)
    (fun i m R hR j => hR j) hd hm ?_ hb0 ?_ ?_ hc
  · calc _ ≤ ∑ _j : Fin (T i), d i := sum_le_sum fun j _ => hR j
      _ = _ := by simp
  · refine hN.congr fun i => ?_
    push_cast; ring
  · have hz := (tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp (real_top hm))).const_mul 128
    rw [mul_zero] at hz
    refine squeeze_zero' (hb0.mono fun i h => mul_nonneg (Nat.cast_nonneg _) h) ?_ hz
    filter_upwards [facts,hd] with i hf hd
    obtain ⟨s,ℓ,a1,a2,a0,a3,a4,a5,a6,a7,a8,a9,a10⟩ := hf
    have hl : 0 < ℓ := by linarith
    have hh : (0:ℝ) < h i := lt_of_lt_of_le (by positivity) a4
    have hL : (0:ℝ) < L i := lt_of_lt_of_le (by positivity) a6
    have hd1 : (1:ℝ) ≤ d i := by exact_mod_cast hd
    have e1 : (h i:ℝ)/2 ≤ (h i:ℝ)-(2*d i:ℕ) := by linarith
    have e2 : (L i:ℝ)/2 ≤ (L i:ℝ)-K i-(2*d i:ℕ) := by linarith
    have e4 : 0 ≤ (L i:ℝ)-K i-(2*d i:ℕ) := by linarith
    have e3 : ((T i:ℝ)*(d i:ℝ)^2/K i)^2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one a0).mpr a9)
    simp only [Function.comp]
    rw [← a10]
    calc (K i:ℝ)*b i ≤ K i*((T i:ℝ)^2*(((h i:ℝ)/K i)^2*(((2*d i:ℕ):ℝ)^2*(1/((h i:ℝ)/2)*
          ((2*d i:ℕ)*(1/((L i:ℝ)/2))))))) := by unfold b v; gcongr
      _ = 32*(((T i:ℝ)*(d i:ℝ)^2/K i)^2*(K i*h i/(d i*L i))) := by push_cast; field_simp; ring
      _ ≤ 32*(1*(2*(s^2*ℓ)*(s^2/ℓ^4)/(1*(s^4/(2*ℓ))))) := by gcongr
      _ = 128*(ℓ^2)⁻¹ := by field_simp; ring
      _ ≤ 128*ℓ⁻¹ := by
          have := inv_anti₀ hl (le_self_pow₀ (by linarith : 1 ≤ ℓ) (n:=2) (by norm_num))
          gcongr
  · filter_upwards [facts] with i hf o p hz hp t ht A hA a ha
    obtain ⟨s,ℓ,a1,a2,a0,a3,a4,a5,a6,a7,a8,_⟩ := hf
    have hl : 0 < ℓ := by linarith
    have hh : (0:ℝ) < h i := lt_of_lt_of_le (by positivity) a4
    have hL : (0:ℝ) < L i := lt_of_lt_of_le (by positivity) a6
    refine (spoiled_pair hz hA ha (d:=d i) (by exact_mod_cast (by linarith : ((2*d i:ℕ):ℝ) < h i))
      (by exact_mod_cast (by linarith : (K i:ℝ)+(2*d i:ℕ) < L i))
      (closed_perDraw _) (fun R hR => hR) t ht).trans ?_
    have e1 : 0 ≤ (h i:ℝ)-(2*d i:ℕ) := by linarith
    have e2 : 0 ≤ (L i:ℝ)-K i-(2*d i:ℕ) := by linarith
    have hv : 0 ≤ v i := by unfold v; positivity
    have h1 := pow_le_pow_left₀ hz.p0 hp 2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hv) (sq_nonneg _)

#print axioms JointRanks.Rare.budget_low
#print axioms JointRanks.Rare.draws_low
end JointRanks.Rare
