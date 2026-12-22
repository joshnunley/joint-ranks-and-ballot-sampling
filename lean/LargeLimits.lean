import LargeUpper

/-! The constant of complete rankings for large samples and large budgets. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare JointRanks.Rankings
variable {ι : Type} {l : Filter ι} {m T N : ι → ℕ}

/-- Two bounds that hold up to any positive error give the equivalent. -/
theorem full_ratio (hm : Tendsto m l atTop) {D : ι → ℝ}
    (h1 : ∀ C : ℝ, 0 < C → C < V 0 → ∀ᶠ i in l, 2*√(C*m i) ≤ D i)
    (h2 : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ i in l, D i ≤ (2*√(V 0+ε)+ε)*√(m i)) :
    Tendsto (fun i => D i/(2*√(V 0*m i))) l (𝓝 1) := by
  have hv := value_pos
  have hv' := sqrt_pos.mpr hv
  have hM := real_top hm
  have hpos : ∀ᶠ i in l, (0:ℝ) < m i := hM.eventually (eventually_gt_atTop 0)
  refine ratio_one ?_ (fun c hc => ?_) fun c hc => ?_
  · filter_upwards [hpos] with i h
    exact mul_pos two_pos (sqrt_pos.mpr (mul_pos hv h))
  · set b := max c (1/2) with hb
    have hb0 : 0 < b := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hb1 : b < 1 := max_lt hc (by norm_num)
    have hb2 : b^2 < 1 := by nlinarith
    filter_upwards [h1 (b^2*V 0) (by positivity) (by nlinarith)] with i h
    refine le_trans ?_ h
    rw [mul_assoc,sqrt_mul (sq_nonneg b),sqrt_sq hb0.le]
    have := mul_le_mul_of_nonneg_right (le_max_left c (1/2)) (sqrt_nonneg (V 0*m i))
    linarith
  · have hc0 : ContinuousAt (fun ε : ℝ => 2*√(V 0+ε)+ε) 0 := by fun_prop
    have hlt : (fun ε : ℝ => 2*√(V 0+ε)+ε) 0 < c*(2*√(V 0)) := by
      simp only [add_zero]
      nlinarith
    have he := hc0.eventually_lt_const hlt
    obtain ⟨δ,hδ,hball⟩ := Metric.eventually_nhds_iff.mp he
    set ε := min (δ/2) 1 with hε
    have hε0 : 0 < ε := lt_min (by linarith) one_pos
    have hε1 : dist ε 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt (by linarith)
    have h3 := hball hε1
    filter_upwards [h2 ε hε0 (min_le_right _ _)] with i h
    refine h.trans ((mul_le_mul_of_nonneg_right h3.le (sqrt_nonneg _)).trans_eq ?_)
    rw [sqrt_mul hv.le]; ring

/-- Theorem 2, third line. -/
theorem sample_large_any (hm : Tendsto m l atTop) (hT : Tendsto (fun i => (T i:ℝ)/√(m i)) l atTop)
    {S : ι → ℝ} (hS : ∀ᶠ i in l, sampleCost (m i) (T i) ≤ S i ∧ S i ≤ earlyDraw (m i) (T i) (m i)) :
    Tendsto (fun i => S i/(2*√(V 0*m i))) l (𝓝 1) := by
  have hM := real_top hm
  refine full_ratio hm (fun C h0 h1 => ?_) fun ε h0 h1 => ?_
  · filter_upwards [hm.eventually (full_lower h0 h1),hS] with i h h2
    exact (h (T i) _ (by simp [perDraw])).trans h2.1
  · filter_upwards [hM.eventually (eventually_ge_atTop 1),
      hT.eventually (eventually_ge_atTop (1/ε^2)),hS] with i hm1 hT1 h2
    have hm0 : (0:ℝ) < m i := by linarith
    have hm0' : 0 < m i := Nat.cast_pos.mp hm0
    have hs : 0 < √(m i:ℝ) := sqrt_pos.mpr hm0
    have hss : √(m i:ℝ)*√(m i) = m i := mul_self_sqrt hm0.le
    have hT2 : √(m i:ℝ)/ε^2 ≤ T i := by
      rw [le_div_iff₀ hs] at hT1
      calc √(m i:ℝ)/ε^2 = 1/ε^2*√(m i) := by ring
        _ ≤ _ := hT1
    have hT0 : (0:ℝ) < T i := lt_of_lt_of_le (by positivity) hT2
    have h := online_upper (T:=T i) (limit:=perDraw (m i)) hm0' h0 h1 hm0' le_rfl
      (Nat.cast_pos.mp hT0) (fun j => (card_le_univ _).trans_eq (Fintype.card_fin _))
    refine h2.2.trans (h.trans ?_)
    have e1 : (m i:ℝ)*missed (m i) (m i) = 0 := by simp [missed]
    have e2 : (m i:ℝ)/((T i:ℝ)*ε) ≤ ε*√(m i) := by
      rw [div_le_iff₀ (by positivity)]
      calc (m i:ℝ) = √(m i:ℝ)*√(m i) := hss.symm
        _ = ε*√(m i)*(√(m i:ℝ)/ε^2*ε) := by field_simp
        _ ≤ _ := by gcongr
    rw [e1,sqrt_mul hm0.le]
    linarith

theorem sample_large (hm : Tendsto m l atTop) (hT : Tendsto (fun i => (T i:ℝ)/√(m i)) l atTop) :
    Tendsto (fun i => sampleCost (m i) (T i)/(2*√(V 0*m i))) l (𝓝 1) :=
  sample_large_any hm hT ((hm.eventually_gt_atTop 0).mono fun _ h => ⟨le_rfl,draw_early h⟩)

/-- Theorem 4, third line. -/
theorem budget_large_any (hm : Tendsto m l atTop) (hN : Tendsto (fun i => (N i:ℝ)/√(m i)) l atTop)
    {F : ι → ℝ} (hF : ∀ᶠ i in l, readCost (m i) (N i) ≤ F i ∧ F i ≤ earlyRead (m i) (N i)) :
    Tendsto (fun i => F i/(2*√(V 0*m i))) l (𝓝 1) := by
  have hM := real_top hm
  have hR : Tendsto (fun i => √(m i:ℝ)) l atTop := tendsto_sqrt_atTop.comp hM
  refine full_ratio hm (fun C h0 h1 => ?_) fun ε h0 h1 => ?_
  · filter_upwards [hm.eventually (full_lower h0 h1),hF] with i h h2
    exact (h (N i) _ (by simp [altogether])).trans h2.1
  have ht := tailTotal_nonneg
  set D := ε/(4*(tailTotal+1)) with hD
  have hD0 : 0 < D := by positivity
  have hDε : D*(4*(tailTotal+1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hD1 : D ≤ 1 := by nlinarith
  set h := ⌈4*(tailTotal+1)/(D^4*ε)⌉₊ with hh
  have hh0 : 0 < h := Nat.ceil_pos.mpr (by positivity)
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh0
  have hh1 : 4*(tailTotal+1)/(D^4*ε) ≤ h := Nat.le_ceil _
  have hc : (D+1/(D^4*h))*tailTotal + D ≤ ε/2 := by
    have e1 : 1/(D^4*h)*tailTotal ≤ ε/4 := by
      rw [div_le_iff₀ (by positivity)] at hh1
      rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
      linarith
    linarith
  filter_upwards [hR.eventually (eventually_ge_atTop (max 1 (max (h:ℝ) (2/D)))),
    hN.eventually (eventually_ge_atTop (max (2*(1+1/D)) (h*(2/ε^2+1)))),hF] with i h2 h3 h4
  have hr1 : 1 ≤ √(m i:ℝ) := (le_max_left _ _).trans h2
  have hr2 : (h:ℝ) ≤ √(m i:ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans h2)
  have hr3 : 2/D ≤ √(m i:ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans h2)
  have hs : 0 < √(m i:ℝ) := by linarith
  have hm0 : (0:ℝ) < m i := sqrt_pos.mp hs
  have hss : √(m i:ℝ)*√(m i) = m i := mul_self_sqrt hm0.le
  rw [le_div_iff₀ hs] at h3
  have hN1 : 2*(1+1/D)*√(m i) ≤ N i := (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le).trans h3
  have hN2 : h*(2/ε^2+1)*√(m i) ≤ N i :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le).trans h3
  set S := N i/h with hS
  have hS1 : 2/ε^2*√(m i) ≤ S := by
    have e1 : (N i:ℝ) ≤ (S+1)*h := by
      have := Nat.lt_div_mul_add (a:=N i) (b:=h) hh0
      have h5 : N i ≤ (S+1)*h := by rw [add_mul,one_mul]; exact this.le
      exact_mod_cast h5
    have e2 : (2/ε^2+1)*√(m i)*h ≤ (S+1)*h := by linarith
    have e3 := le_of_mul_le_mul_right e2 hh'
    linarith
  have hS0 : (0:ℝ) < S := lt_of_lt_of_le (by positivity) hS1
  have hu := large_upper (m:=m i) (N:=N i) hD0 hD1 h0 h1 hh0 (Nat.cast_pos.mp hS0)
    (by
      have : (h:ℝ) ≤ m i := by nlinarith
      exact_mod_cast this)
    (Nat.div_mul_le_self _ _)
    (by
      calc 2*(√(m i:ℝ)/D) = 2/D*√(m i) := by ring
        _ ≤ √(m i:ℝ)*√(m i) := mul_le_mul_of_nonneg_right hr3 hs.le
        _ = _ := hss)
    (by
      calc 2*(√(m i:ℝ)+√(m i:ℝ)/D) = 2*(1+1/D)*√(m i) := by ring
        _ ≤ _ := hN1)
  refine h4.2.trans (hu.trans ?_)
  have e2 : (m i:ℝ)/((S:ℝ)*ε) ≤ ε/2*√(m i) := by
    rw [div_le_iff₀ (by positivity)]
    calc (m i:ℝ) = √(m i:ℝ)*√(m i) := hss.symm
      _ = ε/2*√(m i)*(2/ε^2*√(m i:ℝ)*ε) := by field_simp
      _ ≤ _ := by gcongr
  have e3 := mul_le_mul_of_nonneg_right hc hs.le
  rw [sqrt_mul hm0.le]
  linarith

theorem budget_large (hm : Tendsto m l atTop) (hN : Tendsto (fun i => (N i:ℝ)/√(m i)) l atTop) :
    Tendsto (fun i => readCost (m i) (N i)/(2*√(V 0*m i))) l (𝓝 1) :=
  budget_large_any hm hN ((hm.eventually_gt_atTop 0).mono fun _ h => ⟨le_rfl,read_early h⟩)

#print axioms JointRanks.Reading.sample_large
#print axioms JointRanks.Reading.budget_large
end JointRanks.Reading
