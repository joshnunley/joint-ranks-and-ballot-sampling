import HideCount
import RareSamples

/-! The sizes of the groups satisfy their conditions for every large m. -/
noncomputable section
namespace JointRanks.Hide
open Finset Filter Real
open JointRanks.Rankings (later gain later_nonneg)
open JointRanks.Rare (log_pow_root)
variable {r : ℕ} {x : Fin r → ℝ} {y : ℝ}

/-- Powers of log m are small against √m. -/
theorem master (C : ℝ) : ∀ᶠ m : ℕ in atTop, C ≤ log (m:ℝ) ∧ C*log (m:ℝ)^2 ≤ √(m:ℝ) := by
  have h1 : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC : 0 < |C|+1 := by positivity
  have h3 := ((log_pow_root 2).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(|C|+1) by positivity))
  filter_upwards [h1.eventually_ge_atTop C,h3,eventually_gt_atTop 0] with m a b hm
  refine ⟨a,?_⟩
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  simp only [Function.comp] at b
  rw [div_lt_div_iff₀ hs hC] at b
  have := mul_le_mul_of_nonneg_right (show C ≤ |C|+1 by linarith [le_abs_self C]) (sq_nonneg (log (m:ℝ)))
  linarith

theorem load_low (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) {h : ℝ} (hh : 0 ≤ h) : y^2*h ≤ load x y h := by
  have hc : 0 ≤ Rankings.cost x := sum_nonneg fun i _ => mul_nonneg (hx i) (later_nonneg hx i)
  have hX : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx i
  have : 0 ≤ (∑ i, x i)*(y*h) := by positivity
  unfold load; nlinarith

theorem load_high (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) (hs : ∑ i, x i+y ≤ 1) {h h₀ : ℝ} (h0 : 0 < h₀)
    (hh : h₀ ≤ h) : load x y h ≤ (Rankings.cost x/h₀+1)*h := by
  have hc : 0 ≤ Rankings.cost x := sum_nonneg fun i _ => mul_nonneg (hx i) (later_nonneg hx i)
  have hX : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx i
  have h1 : Rankings.cost x ≤ Rankings.cost x/h₀*h := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h0]; gcongr
  have hh0 : 0 ≤ h := h0.le.trans hh
  have h2 : (∑ i, x i+y)*(y*h) ≤ 1*(1*h) := by gcongr; linarith
  unfold load; linarith

/-- The scale of the groups. -/
def scale (m : ℕ) (x : Fin r → ℝ) (y h : ℝ) : ℝ := √(m/load x y h)

theorem scale_facts (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) (hs : ∑ i, x i+y ≤ 1) {h₀ h : ℝ} {m : ℕ}
    (h0 : 0 < h₀) (hh : h₀ ≤ h) (hm : 0 < m) : 0 < scale m x y h ∧
      scale m x y h^2*load x y h = m ∧ scale m x y h ≤ 1/(y*√h₀)*√m ∧
      y/√(Rankings.cost x/h₀+1)*√(m*h) ≤ scale m x y h*(y*h) ∧ scale m x y h*(y*h) ≤ √(m*h) := by
  have hc0 : 0 ≤ Rankings.cost x := sum_nonneg fun i _ => mul_nonneg (hx i) (later_nonneg hx i)
  have hC1p : 0 < Rankings.cost x/h₀+1 := by positivity
  have hsh : 0 < √h₀ := sqrt_pos.mpr h0
  have hsC : 0 < √(Rankings.cost x/h₀+1) := sqrt_pos.mpr hC1p
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hh0 : 0 < h := h0.trans_le hh
  have hQ1 := load_low hx hy.le hh0.le
  have hQ2 := load_high hx hy.le hs h0 hh
  set C₁ := Rankings.cost x/h₀+1
  set Q := load x y h with hQ
  have hQ0 : 0 < Q := lt_of_lt_of_le (by positivity) hQ1
  set σ := scale m x y h with hσd
  have hσ2 : σ^2 = m/Q := sq_sqrt (by positivity)
  have hσ0 : 0 < σ := sqrt_pos.mpr (by positivity)
  refine ⟨hσ0,by rw [hσ2]; field_simp,?_,?_,?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [hσ2,mul_pow,sq_sqrt hm'.le,div_pow,mul_pow,sq_sqrt h0.le,one_pow,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_left hm'.le (by positivity) ((mul_le_mul_of_nonneg_left hh
      (sq_nonneg y)).trans hQ1)
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,mul_pow,hσ2,sq_sqrt (by positivity),div_pow,sq_sqrt hC1p.le]
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_div_iff₀ hC1p hQ0]
    calc _ = (m*(y^2*h))*Q := by ring
      _ ≤ (m*(y^2*h))*(C₁*h) := mul_le_mul_of_nonneg_left hQ2 (by positivity)
      _ = _ := by ring
  · refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
    rw [mul_pow,hσ2,div_mul_eq_mul_div,div_le_iff₀ hQ0,sq_sqrt (by positivity)]
    calc (m:ℝ)*(y*h)^2 = m*h*(y^2*h) := by ring
      _ ≤ m*h*Q := mul_le_mul_of_nonneg_left hQ1 (by positivity)

/-- The first half of the conditions. -/
theorem sizes_first (hx : ∀ i, 0 ≤ x i) {m L K b : ℕ} {R l σ h ca δ : ℝ} (hy : 0 < y) (hh : 0 < h)
    (hδ : 0 < δ) (hca : 0 < ca) (hRR : R*R = m) (hl : 8 ≤ l) (hR1 : 8*l^2 ≤ R) (hσ0 : 0 < σ)
    (hσa : σ ≤ ca*R) (hσc : σ*(y*h) ≤ R*l) (hK : K = hidden y h σ) (hL : L = ⌊(m:ℝ)/l⌋₊)
    (hb : (b:ℝ) ≤ R) (hG : 2*(r*(ca*(∑ i, later x i)+2))/δ*l ≤ R) (hδl : 2/δ ≤ l) :
    (∑ i, groups x y h σ i:ℝ) + L ≤ δ*m ∧ 2*K ≤ L ∧ 2*b ≤ L ∧ (m:ℝ)/(2*l) ≤ L := by
  set cl := ∑ i, later x i with hcl
  have hcl0 : 0 ≤ cl := sum_nonneg fun i _ => later_nonneg hx i
  have hR0 : 0 < R := by nlinarith
  have hR64 : 64 ≤ R := by nlinarith
  have hRl : 1 ≤ R*l := by nlinarith
  have hm' : (0:ℝ) < m := by rw [← hRR]; positivity
  have hK2 : (K:ℝ) ≤ R*l+1 := by
    rw [hK]; exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  have hL1 : (L:ℝ) ≤ m/l := by rw [hL]; exact Nat.floor_le (by positivity)
  have hL2 : (m:ℝ)/(2*l) ≤ L := by
    have h1 := Nat.lt_floor_add_one ((m:ℝ)/l)
    have h2 : 1 ≤ (m:ℝ)/(2*l) := by
      rw [le_div_iff₀ (by positivity),← hRR]; nlinarith
    have h3 : (m:ℝ)/l = 2*(m/(2*l)) := by field_simp
    rw [← hL] at h1
    linarith
  have hL3 : 4*(R*l) ≤ L := by
    refine le_trans ?_ hL2
    rw [le_div_iff₀ (by positivity),← hRR]
    calc _ = R*(8*l^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hR1 hR0.le
  refine ⟨?_,?_,?_,hL2⟩
  · have h1 (i : Fin r) : (groups x y h σ i:ℝ) ≤ (ca*cl+2)*(R*l) := by
      have h2 := Nat.ceil_lt_add_one (a:=σ*(later x i+y*h))
        (mul_nonneg hσ0.le (add_nonneg (later_nonneg hx i) (by positivity)))
      have h3 : later x i ≤ cl := single_le_sum (fun j _ => later_nonneg hx j) (mem_univ i)
      have h4 : σ*later x i ≤ ca*cl*(R*l) := by
        calc _ ≤ ca*R*cl := mul_le_mul hσa h3 (later_nonneg hx i) (by positivity)
          _ = ca*cl*(R*1) := by ring
          _ ≤ _ := by gcongr; linarith
      have h5 : (groups x y h σ i:ℝ) ≤ σ*(later x i+y*h)+1 := h2.le
      calc _ ≤ _ := h5
        _ = σ*later x i+σ*(y*h)+1 := by ring
        _ ≤ ca*cl*(R*l)+R*l+R*l := by linarith
        _ = _ := by ring
    have h2 : (∑ i, groups x y h σ i:ℝ) ≤ r*((ca*cl+2)*(R*l)) := by
      refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h4 : r*((ca*cl+2)*(R*l)) ≤ δ/2*m := by
      rw [← hRR]
      calc _ = δ/2*(R*(2*(r*(ca*cl+2))/δ*l)) := by field_simp
        _ ≤ δ/2*(R*R) := by gcongr
    have h5 : (m:ℝ)/l ≤ δ/2*m := by
      rw [div_le_iff₀ hδ] at hδl
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  · have : (2*K:ℝ) ≤ L := by linarith
    exact_mod_cast this
  · have : (2*b:ℝ) ≤ L := by nlinarith
    exact_mod_cast this

/-- The second half of the conditions. -/
theorem sizes_second {m L K b d : ℕ} {R l σ h ca c δ : ℝ} (hδ : 0 < δ) (hca : 0 < ca) (hc : 0 < c)
    (hRR : R*R = m) (hl : 8 ≤ l) (hR1 : 8*l^2 ≤ R) (hσ0 : 0 < σ) (hσa : σ ≤ ca*R)
    (hσb : c*R ≤ σ*(y*h)) (hK : σ*(y*h) ≤ K) (hL : (m:ℝ)/(2*l) ≤ L) (hb : (b:ℝ)*l^2 ≤ R)
    (hd : (d:ℝ) ≤ l) (g1 : 1/(δ*c) ≤ l) (g2 : 2/c*l ≤ R) (g3 : 8*ca/δ ≤ l) (g4 : ca/δ*l ≤ R)
    (g5 : 2/(δ*c)*l ≤ R) :
    (b:ℝ) ≤ δ*K ∧ d < K ∧ 4*(b:ℝ)*σ ≤ δ*L ∧ σ ≤ δ*m ∧ 2 ≤ δ*(σ*(y*h)) := by
  have hR0 : 0 < R := by nlinarith
  have hll : l ≤ l^2 := by nlinarith
  have hb1 : (b:ℝ) ≤ R/l^2 := by rw [le_div_iff₀ (by positivity)]; exact hb
  have hcK := hσb.trans hK
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity)] at g1
    calc (b:ℝ) ≤ R/l^2 := hb1
      _ ≤ R/l := div_le_div_of_nonneg_left hR0.le (by linarith) hll
      _ ≤ δ*(c*R) := by rw [div_le_iff₀ (by linarith)]; nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hcK hδ.le
  · have h2 : l < K := by
      have h3 : 2*l ≤ c*R := by
        calc 2*l = c*(2/c*l) := by field_simp
          _ ≤ _ := by gcongr
      linarith
    exact_mod_cast hd.trans_lt h2
  · rw [div_le_iff₀ hδ] at g3
    calc 4*(b:ℝ)*σ ≤ 4*(R/l^2)*(ca*R) := by gcongr
      _ = 4*ca*m/l^2 := by rw [← hRR]; ring
      _ ≤ δ*(m/(2*l)) := by
        rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
        have : 8*ca*(m*l) ≤ l*δ*(m*l) := mul_le_mul_of_nonneg_right g3 (by positivity)
        nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hL hδ.le
  · have h2 : ca/δ ≤ R := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) g4
    rw [div_le_iff₀ hδ] at h2
    calc σ ≤ ca*R := hσa
      _ ≤ R*δ*R := by gcongr
      _ = δ*(R*R) := by ring
      _ = _ := by rw [hRR]
  · have h2 : 2/(δ*c) ≤ R := le_trans (le_mul_of_one_le_right (by positivity) (by linarith)) g5
    rw [div_le_iff₀ (by positivity)] at h2
    calc (2:ℝ) ≤ δ*(c*R) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hσb hδ.le

theorem sizes_large (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) (hs : ∑ i, x i+y ≤ 1) {h₀ δ : ℝ} (h0 : 0 < h₀)
    (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ (h : ℝ) (b d : ℕ), h₀ ≤ h → h ≤ log m →
      (b:ℝ)*log m^2 ≤ √m → (d:ℝ) ≤ log m →
      Sizes m ⌊(m:ℝ)/log m⌋₊ b d x y h (scale m x y h) δ ∧ 0 < scale m x y h ∧
        scale m x y h^2*load x y h = m ∧ c*√(m*h) ≤ hidden y h (scale m x y h) := by
  have hc0 : 0 ≤ Rankings.cost x := sum_nonneg fun i _ => mul_nonneg (hx i) (later_nonneg hx i)
  have hsh : 0 < √h₀ := sqrt_pos.mpr h0
  have hsC : 0 < √(Rankings.cost x/h₀+1) := sqrt_pos.mpr (by positivity)
  obtain ⟨ca,hca⟩ : ∃ ca, ca = 1/(y*√h₀) := ⟨_,rfl⟩
  obtain ⟨c,hc⟩ : ∃ c, c = y/√(Rankings.cost x/h₀+1) := ⟨_,rfl⟩
  have hca0 : 0 < ca := by rw [hca]; positivity
  have hcp : 0 < c := by rw [hc]; positivity
  have hcl0 : 0 ≤ ∑ i, later x i := sum_nonneg fun i _ => later_nonneg hx i
  refine ⟨c,hcp,?_⟩
  obtain ⟨e,he⟩ : ∃ e, e = c*√h₀ := ⟨_,rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  filter_upwards [master 8,master (2*(r*(ca*(∑ i, later x i)+2))/δ),master (2/δ),master (1/(δ*e)),
    master (2/e),master (8*ca/δ),master (ca/δ),master (2/(δ*e)),eventually_gt_atTop 0]
    with m ⟨a1,b1⟩ ⟨a2,b2⟩ ⟨a3,b3⟩ ⟨a4,b4⟩ ⟨a5,b5⟩ ⟨a6,b6⟩ ⟨a7,b7⟩ ⟨a8,b8⟩ hm0 h b d hh hhl hb hd
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hRR : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hh0 : 0 < h := h0.trans_le hh
  obtain ⟨s1,s2,s3,s4,s5⟩ := scale_facts hx hy hs h0 hh hm0
  rw [← hca] at s3
  rw [← hc] at s4
  have hll : log (m:ℝ) ≤ log (m:ℝ)^2 := by nlinarith
  have big {t : ℝ} (ht : 0 ≤ t) (h : t*log (m:ℝ)^2 ≤ √m) : t*log (m:ℝ) ≤ √m :=
    (mul_le_mul_of_nonneg_left hll ht).trans h
  have s6 : scale m x y h*(y*h) ≤ √m*log m := by
    refine s5.trans ?_
    rw [sqrt_mul hm'.le]
    refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
    exact (sqrt_le_sqrt (hhl.trans hll)).trans_eq (sqrt_sq (by linarith))
  have s7 : e*√m ≤ scale m x y h*(y*h) := by
    refine le_trans ?_ s4
    rw [he,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hcp.le
    rw [← sqrt_mul h0.le]
    exact sqrt_le_sqrt (by rw [mul_comm (m:ℝ)]; exact mul_le_mul_of_nonneg_right hh hm'.le)
  have hb2 : (b:ℝ) ≤ √m := by
    refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) ?_) hb
    nlinarith
  obtain ⟨t1,t2,t3,t4⟩ := sizes_first hx hy hh0 hδ hca0 hRR a1 b1 s1 s3 s6 rfl rfl hb2
    (big (by positivity) b2) a3
  obtain ⟨t5,t6,t7,t8,t9⟩ := sizes_second (K:=hidden y h (scale m x y h)) hδ hca0 he0 hRR a1 b1 s1 s3
    s7 (Nat.le_ceil _) t4 hb hd a4 (big (by positivity) b5) a6 (big (by positivity) b7)
    (big (by positivity) b8)
  exact ⟨⟨t1,t2,t3,t5,t6,t7,t8,t9⟩,s1,s2,s4.trans (Nat.le_ceil _)⟩

#print axioms JointRanks.Hide.sizes_large
end JointRanks.Hide
