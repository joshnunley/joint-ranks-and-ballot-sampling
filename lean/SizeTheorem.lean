import SizeLimit

/-! The electorate-size theorem: the uniform order min(n, √(m log m)) and the sharp constant. -/
noncomputable section
namespace JointRanks.Size
open Finset Equiv Filter Topology Real JointRanks.Reading JointRanks.Rare JointRanks.Degree

theorem lead_one {m : ℕ} (h : 4 ≤ log m) : tableLead m 1 = scale m := by
  unfold tableLead scale
  rw [value_large (by push_cast; linarith),
    show (m:ℝ)*log m/2 = 2^2*(m*(log m/(8*((1:ℕ):ℝ)^2))) by push_cast; ring,
    sqrt_mul (show (0:ℝ) ≤ 2^2 by norm_num),sqrt_sq two_pos.le]

theorem both_le {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    sizedCost (both m) n ≤ sizedCost (tableStats m 1) n :=
  sized_mono hm hn fun _ _ h κ hκ => h κ (Or.inl hκ)

theorem order_lower : ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n →
    1/56*min (n:ℝ) (scale m) ≤ sizedCost (both m) n := by
  filter_upwards [scale_small 2 (show (0:ℝ) < 1/2 by norm_num),eventually_gt_atTop 0] with m h1 hm n hn
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hs := scale_nonneg m
  set z := min ((n:ℝ)/4) (scale m) with hz
  have hz0 : 0 ≤ z := le_min (by positivity) hs
  have hzn : min (n:ℝ) (scale m) ≤ 4*z := by
    rcases le_total ((n:ℝ)/4) (scale m) with h | h
    · rw [hz,min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [hz,min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  by_cases hz1 : z < 1
  · have := sized_one hm hn (both m)
    linarith
  rw [not_lt] at hz1
  set b := ⌊z⌋₊ with hb
  have hb1 : (b:ℝ) ≤ z := Nat.floor_le hz0
  have hb2 : z < b+1 := Nat.lt_floor_add_one _
  have hb0 : 0 < b := Nat.floor_pos.mpr hz1
  have hb3 : (1:ℝ) ≤ b := Nat.one_le_cast.mpr hb0
  have hbs : (b:ℝ) ≤ scale m := hb1.trans (min_le_right _ _)
  have hbn : 4*b ≤ n := by
    have : (b:ℝ) ≤ n/4 := hb1.trans (min_le_left _ _)
    have : ((4*b:ℕ):ℝ) ≤ n := by push_cast; linarith
    exact_mod_cast this
  have hn₀ : 1*b*(2*(1+1)) = 4*b := by ring
  have hsq : (((1:ℕ):ℝ)*b)^2 ≤ m*harm b := by
    by_cases h : √(m:ℝ) ≤ b+1
    · exact square_room hm (by push_cast; linarith) h
    · have h2 : (b:ℝ) ≤ √m := by linarith [not_le.mp h]
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg b) h2 2
      rw [sq_sqrt hm'.le] at h3
      have h4 := mul_le_mul_of_nonneg_left (harm_one hb0) hm'.le
      push_cast; rw [one_mul]; linarith
  refine le_csInf ⟨_,sized_nonempty hm hn _⟩ fun F hF => ?_
  have hF0 := hF.1
  have hq : 0 < n/(1*b*(2*(1+1))) := Nat.div_pos (by omega) (by omega)
  rw [show n = n/(1*b*(2*(1+1)))*(1*b*(2*(1+1)))+n%(1*b*(2*(1+1))) from
    (Nat.div_add_mod' _ _).symm] at hF
  have key := size_finite one_pos one_pos hb0 hq (show (0:ℝ) < 1/2 by norm_num) le_rfl
    (by push_cast; linarith) (Nat.mod_lt _ (by omega)).le hsq hF
  have h6 : (2:ℝ)/(n/(1*b*(2*(1+1))):ℕ) ≤ 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hq)]
    have : (1:ℝ) ≤ (n/(1*b*(2*(1+1))):ℕ) := Nat.one_le_cast.mpr hq
    linarith
  have h7 : (1+1/((1:ℕ):ℝ))/(1-1/2)+((1:ℕ):ℝ)/((1:ℕ):ℝ)+2/(n/(1*b*(2*(1+1))):ℕ) ≤ 7 := by
    have : (1+1/((1:ℕ):ℝ))/(1-1/2)+((1:ℕ):ℝ)/((1:ℕ):ℝ) = 5 := by norm_num
    linarith
  have h8 : (b:ℝ) ≤ F*7 := by
    have h9 := key.trans (mul_le_mul_of_nonneg_left h7 hF0)
    push_cast at h9; linarith
  linarith

theorem scale_mono {m m' : ℕ} (h0 : 0 < m) (h : m ≤ m') : scale m ≤ scale m' := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr h0
  have h1 : (m:ℝ) ≤ m' := Nat.cast_le.mpr h
  have := log_le_log hm h1
  have := log_natCast_nonneg m
  unfold scale
  gcongr

/-- The electorate-size theorem, uniform order, with and without head-to-head totals. -/
theorem size_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m n : ℕ, 2 ≤ m → 1 ≤ n →
    c*min (n:ℝ) (scale m) ≤ sizedCost (both m) n ∧
      sizedCost (both m) n ≤ sizedCost (tableStats m 1) n ∧
      sizedCost (tableStats m 1) n ≤ C*min (n:ℝ) (scale m) := by
  have hL : ∀ᶠ m : ℕ in atTop, 4 ≤ log (m:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨m₀,h0⟩ := eventually_atTop.mp (order_lower.and ((table_upper one_pos le_rfl).and hL))
  have h2 : 0 < scale 2 := by
    unfold scale
    have : 0 < log ((2:ℕ):ℝ) := log_pos (by norm_num)
    exact sqrt_pos.mpr (by positivity)
  set M := m₀+2 with hM
  have hsM : 0 < scale M := h2.trans_le (scale_mono two_pos (by omega))
  refine ⟨min (1/56) (1/scale M),max 2 (M/scale 2),by positivity,by positivity,fun m n hm hn => ?_⟩
  have hm0 : 0 < m := by omega
  have hs : scale 2 ≤ scale m := scale_mono two_pos hm
  have hs0 : 0 < scale m := h2.trans_le hs
  have hn' : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hz : 0 < min (n:ℝ) (scale m) := lt_min (by linarith) hs0
  refine ⟨?_,both_le hm0 hn,?_⟩
  · by_cases h : m₀ ≤ m
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hz.le).trans ((h0 m h).1 n hn)
    · refine le_trans ?_ (sized_one hm0 hn _)
      calc _ ≤ 1/scale M*scale M := by
            refine mul_le_mul (min_le_right _ _) ((min_le_right _ _).trans
              (scale_mono hm0 (by omega))) hz.le (by positivity)
        _ = 1 := by field_simp
  · rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · refine (sized_voters hm0 hn rfl (Set.Subset.refl _)).trans ?_
      exact le_mul_of_one_le_left (by positivity) (one_le_two.trans (le_max_left _ _))
    · by_cases h : m₀ ≤ m
      · have h3 := (h0 m h).2.1 1 one_pos hm0
        rw [lead_one (h0 m h).2.2] at h3
        refine (sized_le hm0 hn).trans (h3.trans ?_)
        exact mul_le_mul_of_nonneg_right (by linarith [le_max_left (2:ℝ) (M/scale 2)]) hs0.le
      · refine (csInf_le (sized_below _ _) (sized_nonempty hm0 hn _)).trans ?_
        have h4 : (m:ℝ) ≤ M := Nat.cast_le.mpr (by omega)
        calc (m:ℝ) ≤ M/scale 2*scale 2 := by rw [div_mul_cancel₀ _ h2.ne']; exact h4
          _ ≤ _ := mul_le_mul (le_max_right _ _) hs h2.le (by positivity)

variable {ι : Type} {l : Filter ι} {m n : ι → ℕ}

/-- Any data between the position counts and both kinds of counts have the sharp constant. -/
theorem size_between (hm : Tendsto m l atTop) (hn : Tendsto (fun i => (n i:ℝ)/scale (m i)) l atTop)
    {D : ι → ℝ} (h1 : ∀ i, 0 < m i → 0 < n i → sizedCost (both (m i)) (n i) ≤ D i)
    (h2 : ∀ i, 0 < m i → 0 < n i → D i ≤ sizedCost (tableStats (m i) 1) (n i)) :
    Tendsto (fun i => D i/scale (m i)) l (𝓝 1) := by
  have hm0 := hm.eventually_gt_atTop 0
  have hs : ∀ᶠ i in l, 0 < scale (m i) := (scale_top.comp hm).eventually_gt_atTop 0
  have hL : ∀ᶠ i in l, 4 ≤ log (m i:ℝ) :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)).eventually_ge_atTop _
  have hn0 : ∀ᶠ i in l, 0 < n i := by
    filter_upwards [hn.eventually_gt_atTop 0] with i h
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0,Nat.cast_zero,zero_div] at h
    exact lt_irrefl _ h
  refine ratio_one hs (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨ε,e1,e2⟩ := exists_between (show 0 < min (1-c) 1 from lt_min (by linarith) one_pos)
    obtain ⟨C,hC⟩ := size_sharp e1 (e2.trans_le (min_le_right _ _))
    filter_upwards [hm.eventually hC,hn.eventually_ge_atTop C,hs,hm0,hn0] with i a1 a2 a3 a4 a5
    refine le_trans ?_ ((a1 (n i) ((le_div_iff₀ a3).mp a2)).trans (h1 i a4 a5))
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (1-c) 1]) a3.le
  · obtain ⟨ε,e1,e2⟩ := exists_between (show 0 < min (c-1) 1 from lt_min (by linarith) one_pos)
    filter_upwards [hm.eventually (table_upper e1 (e2.le.trans (min_le_right _ _))),hs,hm0,hn0,hL]
      with i a1 a2 a3 a4 a5
    have h3 := a1 1 one_pos a3
    rw [lead_one a5] at h3
    refine (h2 i a3 a4).trans ((sized_le a3 a4).trans (h3.trans ?_))
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (c-1) 1]) a2.le

/-- The electorate-size theorem, sharp constant. -/
theorem size_limit (hm : Tendsto m l atTop) (hn : Tendsto (fun i => (n i:ℝ)/scale (m i)) l atTop) :
    Tendsto (fun i => sizedCost (both (m i)) (n i)/scale (m i)) l (𝓝 1) ∧
      Tendsto (fun i => sizedCost (tableStats (m i) 1) (n i)/scale (m i)) l (𝓝 1) :=
  ⟨size_between hm hn (fun _ _ _ => le_rfl) fun _ => both_le,
    size_between hm hn (fun _ => both_le) fun _ _ _ => le_rfl⟩

#print axioms JointRanks.Size.size_order
#print axioms JointRanks.Size.size_limit
end JointRanks.Size
