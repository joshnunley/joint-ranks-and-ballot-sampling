import MoreDraws
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-! The order of the distortion, uniformly over all sample sizes and budgets. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare JointRanks.Rankings

/-- The common order √(m (1 + log⁺(√m/T))). -/
def order (m T : ℕ) : ℝ := √((m:ℝ)*(1+log⁺ (√(m:ℝ)/T)))

theorem two_root (x : ℝ) : 2*√x = √(4*x) := by
  rw [sqrt_mul (by norm_num) x,show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]

theorem order_ge (m T : ℕ) : √(m:ℝ) ≤ order m T := by
  refine sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg m) ?_)
  linarith [posLog_nonneg (x:=√(m:ℝ)/T)]

theorem order_split (m T : ℕ) : order m T = √m*√(1+log⁺ (√(m:ℝ)/T)) :=
  sqrt_mul (Nat.cast_nonneg m) _

theorem small_field {m T : ℕ} (hm : 0 < m) (h : m < 4) {limit : Asked T m → Prop}
    (h0 : limit fun _ => ∅) : preset T m limit ≤ 2*√(m:ℝ) := by
  refine (early_field hm h0).trans ?_
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : (m:ℝ) ≤ 4 := by exact_mod_cast h.le
  have h2 : √(m:ℝ) ≤ 2 := by rw [sqrt_le_left (by norm_num)]; linarith
  nlinarith [mul_self_sqrt hm'.le,sqrt_nonneg (m:ℝ)]

/-- A harmonic head and a uniform tail of comparable size. -/
theorem head_order {m T : ℕ} (hm : 0 < m) {x : ℝ} (hx : 1 ≤ x) (hl : log x ≤ 2*log⁺ (√(m:ℝ)/T)) :
    √((m:ℝ)*H ⌈√x⌉₊) ≤ 2*order m T := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h1 := H_root hx
  have h2 := posLog_nonneg (x:=√(m:ℝ)/T)
  unfold order
  rw [two_root]
  refine sqrt_le_sqrt ?_
  rw [← mul_assoc,mul_comm (4:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) hm'.le

/-- One harmonic read. -/
theorem read_order {m T : ℕ} (hm : 0 < m) (hT : 0 < T) {limit : Asked T m → Prop}
    (h0 : limit fun _ => ∅) (h1 : ∀ r : Fin m, limit fun i => if i = ⟨0,hT⟩ then {r} else ∅) :
    preset T m limit ≤ √((m:ℝ)*H ⌈√(m:ℝ)⌉₊) + √m := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs := sqrt_pos.mpr hm'
  refine (harmonic_upper hm h0 ⟨0,hT⟩ h1 (Nat.ceil_pos.mpr hs)).trans (add_le_add_right ?_ _)
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.ceil_pos.mpr hs))]
  calc (m:ℝ) = √(m:ℝ)*√m := (mul_self_sqrt hm'.le).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hs.le

theorem sample_order_upper {m T : ℕ} (hm : 0 < m) (hT : 0 < T) :
    earlyDraw m T m ≤ (tailTotal+4)*order m T := by
  have ht := tailTotal_nonneg
  have ho := order_ge m T
  have hs := sqrt_nonneg (m:ℝ)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have all : ∀ S : Asked T m, perDraw m S := fun S j =>
    (card_le_univ _).trans_eq (Fintype.card_fin m)
  rcases Nat.lt_or_ge 1 T with h | h
  · by_cases h4 : m < 4
    · refine (small_field hm h4 (all _)).trans ?_
      nlinarith
    set x := max 1 (√(m:ℝ)/T) with hx
    have hx1 : 1 ≤ x := le_max_left _ _
    have hl : log x = log⁺ (√(m:ℝ)/T) := (posLog_eq_log_max_one (by positivity)).symm
    have h1 := sample_upper (T:=T) (limit:=perDraw m) (by omega) h
      (h:=⌈√x⌉₊) (Nat.ceil_pos.mpr (sqrt_pos.mpr (by linarith)))
      (by
        refine (le_max_right 1 _).trans ?_
        rw [← hx,← sq_sqrt (show 0 ≤ x by linarith)]
        exact pow_le_pow_left₀ (sqrt_nonneg _) (by rw [sqrt_sq (sqrt_nonneg x)]; exact Nat.le_ceil _) 2)
      all
    have h2 := head_order (T:=T) hm hx1 (by rw [hl]; linarith [posLog_nonneg (x:=√(m:ℝ)/T)])
    refine h1.trans ?_
    nlinarith
  · obtain rfl : T = 1 := by omega
    have h1 := read_order (T:=1) hm one_pos (limit:=perDraw m) (all _) fun _ => all _
    have h2 := head_order (T:=1) hm hm' (by
      rw [Nat.cast_one,div_one]
      have : log √(m:ℝ) ≤ log⁺ √(m:ℝ) := le_max_right _ _
      rw [log_sqrt (by linarith)] at this
      linarith)
    refine h1.trans ?_
    nlinarith

/-- Along an ultrafilter a real function diverges or is bounded. -/
theorem top_or_bounded {ι : Type} (l : Ultrafilter ι) (f : ι → ℝ) :
    Tendsto f l atTop ∨ ∃ B, ∀ᶠ i in (l : Filter ι), f i ≤ B := by
  by_cases h : ∃ B, ∀ᶠ i in (l : Filter ι), f i ≤ B
  · exact Or.inr h
  · push Not at h
    exact Or.inl (tendsto_atTop.mpr fun B => (h B).mono fun i hi => hi.le)

/-- A uniform bound follows from bounds along ultrafilters with m → ∞. -/
theorem uniform_ratio {F G : ℕ → ℕ → ℝ} (hG : ∀ m T, 0 < m → 0 < T → 0 < G m T)
    (h1 : ∀ m T, 0 < m → 0 < T → F m T ≤ m*G m T)
    (h : ∀ (l : Ultrafilter ℕ) (m T : ℕ → ℕ), Tendsto m l atTop → (∀ i, 0 < T i) →
      ∃ C, ∀ᶠ i in (l : Filter ℕ), F (m i) (T i) ≤ C*G (m i) (T i)) :
    ∃ C, 0 < C ∧ ∀ m T, 0 < m → 0 < T → F m T ≤ C*G m T := by
  by_contra hc
  push Not at hc
  choose m T hm hT hF using fun n : ℕ => hc ((n:ℝ)+1) (by positivity)
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hmn (n) : n + 1 < m n := by
    have h2 := (hF n).trans_le (h1 _ _ (hm n) (hT n))
    have h3 := lt_of_mul_lt_mul_right h2 (hG _ _ (hm n) (hT n)).le
    exact_mod_cast h3
  have hm' : Tendsto m l atTop :=
    (tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hmn n).le) tendsto_id).mono_left hl
  obtain ⟨C,hC⟩ := h l m T hm' hT
  have hC' : ∀ᶠ n : ℕ in (l : Filter ℕ), C ≤ (n:ℝ) :=
    hl ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop C))
  obtain ⟨n,h4,h5⟩ := (hC.and hC').exists
  have h6 := lt_of_mul_lt_mul_right ((hF n).trans_le h4) (hG _ _ (hm n) (hT n)).le
  linarith

/-- Theorem 2, uniform order. -/
theorem sample_order : ∃ c C : ℝ, 0 < c ∧ ∀ m T : ℕ, 0 < m → 0 < T →
    c*order m T ≤ sampleCost m T ∧ sampleCost m T ≤ C*order m T := by
  have hpos (m T : ℕ) (hm : 0 < m) (_ : 0 < T) : 0 < order m T :=
    lt_of_lt_of_le (sqrt_pos.mpr (Nat.cast_pos.mpr hm)) (order_ge m T)
  have hcost (m T : ℕ) (hm : 0 < m) (_ : 0 < T) : 1 ≤ sampleCost m T :=
    distortion_one hm (by simp [perDraw])
  suffices hs : ∃ C, 0 < C ∧ ∀ m T, 0 < m → 0 < T → order m T ≤ C*sampleCost m T by
    obtain ⟨C,hC,h⟩ := hs
    refine ⟨1/C,tailTotal+4,by positivity,fun m T hm hT => ⟨?_,(draw_early hm).trans (sample_order_upper hm hT)⟩⟩
    rw [one_div_mul_eq_div,div_le_iff₀ hC,mul_comm]
    exact h m T hm hT
  refine uniform_ratio (F:=order) (G:=sampleCost)
    (fun m T hm hT => lt_of_lt_of_le one_pos (hcost m T hm hT))
    (fun m T hm hT => by
      refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg m) (hcost m T hm hT))
      have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
      have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
      refine sqrt_le_iff.mpr ⟨by linarith,?_⟩
      have h1 : √(m:ℝ)/T ≤ m := (div_le_self (sqrt_nonneg _) hT').trans
        (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
      have h2 : log⁺ (√(m:ℝ)/T) ≤ m-1 := by
        refine (posLog_le_posLog (by positivity) h1).trans ?_
        rw [posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hm')]
        exact log_le_sub_one_of_pos (by linarith)
      nlinarith)
    fun l m T hm hT => ?_
  have hM := real_top hm
  have hm1 := hM.eventually (eventually_gt_atTop 1)
  rcases top_or_bounded l fun i => √(m i:ℝ)/T i with hR | ⟨B,hB⟩
  · rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (f:=(l : Filter ℕ)) fun i =>
      (show T i = 1 ∨ 2 ≤ T i by have := hT i; omega)) with h1 | h2
    · refine ⟨4,?_⟩
      have key := one_draw hm (hm.eventually (eventually_gt_atTop 0))
      have hlog := (tendsto_log_atTop.comp hM).eventually (eventually_ge_atTop 2)
      filter_upwards [key.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),h1,hlog,hm1]
        with i h3 h4 h5 h6
      have h5 : 2 ≤ log (m i:ℝ) := h5
      have hm0 : (0:ℝ) < m i := by linarith
      rw [lt_div_iff₀ (sqrt_pos.mpr (mul_pos hm0 (by linarith)))] at h3
      have h7 : order (m i) (T i) ≤ 2*√((m i:ℝ)*(log (m i)/2)) := by
        rw [two_root]
        refine sqrt_le_sqrt ?_
        rw [h4,Nat.cast_one,div_one,posLog_eq_log (by
          rw [abs_of_nonneg (sqrt_nonneg _)]; exact one_le_sqrt.mpr h6.le),log_sqrt hm0.le]
        nlinarith
      have h8 : sampleCost (m i) (T i) = drawCost (m i) 1 (m i) := by rw [h4]; rfl
      rw [h8]
      linarith
    · refine ⟨4,?_⟩
      have key := few_draws h2 hR
      have hlog := (tendsto_log_atTop.comp hR).eventually (eventually_ge_atTop 1)
      filter_upwards [key.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),hlog,hm1,
        hR.eventually (eventually_ge_atTop 1)] with i h3 h5 h6 h7
      have h5 : 1 ≤ log (√(m i:ℝ)/T i) := h5
      have hm0 : (0:ℝ) < m i := by linarith
      rw [lt_div_iff₀ (sqrt_pos.mpr (mul_pos (by linarith) (by linarith)))] at h3
      have h7 : order (m i) (T i) ≤ 2*√((m i:ℝ)/2*log (√(m i:ℝ)/T i)) := by
        rw [two_root]
        refine sqrt_le_sqrt ?_
        rw [posLog_eq_log (by rwa [abs_of_nonneg (by positivity)])]
        nlinarith
      linarith
  · have hv := value_pos
    have hv' : 0 < √(V 0/2) := sqrt_pos.mpr (by linarith)
    refine ⟨√(1+log⁺ B)/(2*√(V 0/2)),?_⟩
    filter_upwards [hm.eventually (full_lower (C:=V 0/2) (by linarith) (by linarith)),hB] with i h3 h4
    have h5 := h3 (T i) (perDraw (m i)) (by simp [perDraw])
    rw [sqrt_mul (by linarith)] at h5
    rw [order_split]
    have h6 : √(1+log⁺ (√(m i:ℝ)/T i)) ≤ √(1+log⁺ B) :=
      sqrt_le_sqrt (by linarith [posLog_le_posLog (by positivity) h4])
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    calc √(m i:ℝ)*√(1+log⁺ (√(m i:ℝ)/T i))*(2*√(V 0/2)) ≤
          √(m i:ℝ)*√(1+log⁺ B)*(2*√(V 0/2)) := by gcongr
      _ = √(1+log⁺ B)*(2*(√(V 0/2)*√(m i))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 (sqrt_nonneg _)

theorem read_order_top {m N : ℕ} (hm : 4 ≤ m) (hN8 : 8 ≤ N) (hN : (N:ℝ) ≤ √m) {B : ℕ}
    (hB : 0 < B) (hR : √(m:ℝ)/N ≤ B) {a : ℕ} (ha0 : 0 < a) (ha : 8*(√(m:ℝ)/N) ≤ 2^a) :
    earlyRead m N ≤ (√(H B) + (2*tailTotal+1) + 2 + 3*a + 64*(B:ℝ)^2)*√m := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs := sqrt_pos.mpr hm'
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha0
  have hs1 : 1 ≤ √(m:ℝ) := one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ m))
  have h := budget_upper (m:=m) (N:=N) hm hN8 hN hB hR (s:=4) (a:=a) (by norm_num) ha0 ha
    (E:=a*√m) (by positivity)
    (by
      calc (N:ℝ)*(a*√m) ≤ √m*(a*√m) := by gcongr
        _ = a*(√m*√m) := by ring
        _ = _ := by rw [hss])
    (by
      rw [mul_pow,sq √(m:ℝ),hss]
      exact le_of_eq (by norm_num; ring))
  refine h.trans ?_
  rw [sqrt_mul hm'.le,sqrt_mul hm'.le,show √((4:ℕ):ℝ) = 2 by
    rw [show ((4:ℕ):ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
  have h1 : 64*(a:ℝ)^2*(m:ℝ)^2/((N:ℝ)^2*(a*√m)^2) ≤ 64*(B:ℝ)^2*√m := by
    have e1 : 64*(a:ℝ)^2*(m:ℝ)^2/((N:ℝ)^2*(a*√m)^2) = 64*(√m/N)^2 := by
      nth_rewrite 1 [← hss]
      field_simp
    rw [e1]
    have e2 : (√(m:ℝ)/N)^2 ≤ (B:ℝ)^2 := pow_le_pow_left₀ (by positivity) hR 2
    calc 64*(√(m:ℝ)/N)^2 ≤ 64*(B:ℝ)^2*1 := by linarith
      _ ≤ _ := by gcongr
  linarith

/-- Upper order with all reads chosen in advance. -/
theorem read_order_upper : ∃ C : ℝ, 0 < C ∧ ∀ m N : ℕ, 0 < m → 0 < N →
    earlyRead m N ≤ C*order m N := by
  have hge1 (m N : ℕ) (hm : 0 < m) : 1 ≤ order m N :=
    (one_le_sqrt.mpr (by exact_mod_cast hm)).trans (order_ge m N)
  refine uniform_ratio (F:=earlyRead) (G:=order) (fun m N hm _ => one_pos.trans_le (hge1 m N hm))
    (fun m N hm _ => (early_field hm (by simp [altogether])).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg m) (hge1 m N hm))) fun l m N hm hN => ?_
  have hM := real_top hm
  have hm1 := hM.eventually (eventually_ge_atTop 1)
  have hroot : Tendsto (fun i => √(m i:ℝ)) l atTop := tendsto_sqrt_atTop.comp hM
  rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (f:=(l : Filter ℕ)) fun i =>
      le_total (N i:ℝ) ((m i:ℝ)^((3:ℝ)/8))) with h1 | h1
  · -- few reads, one harmonic read is enough
    refine ⟨6,?_⟩
    filter_upwards [h1,hm1] with i h1 h2
    have hm0 : (0:ℝ) < m i := by linarith
    have hm0' : 0 < m i := Nat.cast_pos.mp hm0
    have hN0 : (0:ℝ) < N i := Nat.cast_pos.mpr (hN i)
    have hs := sqrt_nonneg (m i:ℝ)
    have hr := read_order (T:=N i) hm0' (hN i) (limit:=altogether (N i)) (by simp [altogether])
      (altogether_one (hN i) _)
    have e1 : log (m i) ≤ 8*log⁺ (√(m i:ℝ)/N i) := by
      have e2 : (m i:ℝ)^((1:ℝ)/8) ≤ √(m i:ℝ)/N i := by
        rw [le_div_iff₀ hN0]
        calc (m i:ℝ)^((1:ℝ)/8)*N i ≤ (m i:ℝ)^((1:ℝ)/8)*(m i:ℝ)^((3:ℝ)/8) := by gcongr
          _ = √(m i:ℝ) := by rw [← rpow_add hm0,sqrt_eq_rpow]; norm_num
      have e3 := posLog_le_posLog (by positivity) e2
      have e4 : log ((m i:ℝ)^((1:ℝ)/8)) ≤ log⁺ ((m i:ℝ)^((1:ℝ)/8)) := le_max_right _ _
      rw [log_rpow hm0] at e4
      linarith
    have e5 : √((m i:ℝ)*H ⌈√(m i:ℝ)⌉₊) ≤ 2*order (m i) (N i) := by
      unfold order
      rw [two_root]
      refine sqrt_le_sqrt ?_
      have := H_root h2
      rw [← mul_assoc,mul_comm (4:ℝ),mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hm0.le
      linarith
    have := order_ge (m i) (N i)
    change preset _ _ _ ≤ _
    linarith
  · have hN2 : Tendsto (fun i => (N i:ℝ)^2/√((m i:ℝ)*log (m i))) l atTop := by
      have e1 : Tendsto (fun i => (m i:ℝ)^((1:ℝ)/8)) l atTop :=
        (tendsto_rpow_atTop (by norm_num)).comp hM
      have e6 : Tendsto (fun i => (m i:ℝ)^((1:ℝ)/8)*(1/2)) l atTop :=
        Tendsto.atTop_mul_const (show (0:ℝ) < 1/2 by norm_num) e1
      refine tendsto_atTop_mono' (l : Filter ℕ) ?_ e6
      filter_upwards [h1,hM.eventually (eventually_gt_atTop 1)] with i h1 h2
      have hm0 : (0:ℝ) < m i := by linarith
      have hl := log_pos h2
      have e2 : √((m i:ℝ)*log (m i)) ≤ 2*(m i:ℝ)^((5:ℝ)/8) := by
        refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
        have e3 := log_le_rpow_div hm0.le (show (0:ℝ) < 1/4 by norm_num)
        have e4 : ((m i:ℝ)^((5:ℝ)/8))^2 = m i*(m i:ℝ)^((1:ℝ)/4) := by
          rw [← rpow_natCast,← rpow_mul hm0.le]
          nth_rewrite 2 [← rpow_one (m i:ℝ)]
          rw [← rpow_add hm0]; norm_num
        rw [mul_pow,e4]
        have : (m i:ℝ)*log (m i) ≤ m i*((m i:ℝ)^((1:ℝ)/4)/(1/4)) :=
          mul_le_mul_of_nonneg_left e3 hm0.le
        linarith
      rw [le_div_iff₀ (sqrt_pos.mpr (mul_pos hm0 hl))]
      have e5 : ((m i:ℝ)^((3:ℝ)/8))^2 ≤ (N i:ℝ)^2 := pow_le_pow_left₀ (by positivity) h1 2
      refine le_trans ?_ e5
      calc (m i:ℝ)^((1:ℝ)/8)*(1/2)*√((m i:ℝ)*log (m i)) ≤
            (m i:ℝ)^((1:ℝ)/8)*(1/2)*(2*(m i:ℝ)^((5:ℝ)/8)) := by gcongr
        _ = (m i:ℝ)^((1:ℝ)/8)*(m i:ℝ)^((5:ℝ)/8) := by ring
        _ = _ := by rw [← rpow_add hm0,← rpow_natCast,← rpow_mul hm0.le]; norm_num
    rcases top_or_bounded l fun i => √(m i:ℝ)/N i with hR | ⟨B,hB⟩
    · refine ⟨2,?_⟩
      have key := budget_medium_any hR hN2 ((hm.eventually_gt_atTop 0).mono fun i h => ⟨read_early h,le_rfl⟩)
      filter_upwards [key.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),hm1,
        hR.eventually (eventually_gt_atTop 1)] with i h3 h4 h5
      have hm0 : (0:ℝ) < m i := by linarith
      rw [div_lt_iff₀ (sqrt_pos.mpr (mul_pos hm0 (log_pos h5)))] at h3
      refine h3.le.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
        (mul_le_mul_of_nonneg_left ?_ hm0.le)) (by norm_num))
      have : log (√(m i:ℝ)/N i) ≤ log⁺ (√(m i:ℝ)/N i) := le_max_right _ _
      linarith
    · -- compare with at most √m reads
      set b := ⌈2*max B 1⌉₊ with hb
      have hb1 : 2*max B 1 ≤ b := Nat.le_ceil _
      have hb2 : 0 < b := Nat.ceil_pos.mpr (by have := le_max_right B 1; linarith)
      have hb3 : 8*(b:ℝ) ≤ 2^(b+3) := by
        have : (b:ℝ) < 2^b := by exact_mod_cast Nat.lt_two_pow_self
        rw [pow_add]; linarith
      refine ⟨√(H b) + (2*tailTotal+1) + 2 + 3*((b+3:ℕ):ℝ) + 64*(b:ℝ)^2,?_⟩
      filter_upwards [hB,hm1,hroot.eventually (eventually_ge_atTop (18*max B 1))] with i h3 h4 h5
      have hm0 : (0:ℝ) < m i := by linarith
      have hB1 : 1 ≤ max B 1 := le_max_right _ _
      have hs : 0 < √(m i:ℝ) := by linarith
      have hss : √(m i:ℝ)*√(m i) = m i := mul_self_sqrt hm0.le
      have hN0 : (0:ℝ) < N i := Nat.cast_pos.mpr (hN i)
      set N' := min (N i) ⌊√(m i:ℝ)⌋₊ with hN'
      have k1 : (N':ℝ) ≤ √(m i) :=
        (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hs.le)
      have k2 : √(m i:ℝ)/(2*max B 1) ≤ N' := by
        rw [hN',Nat.cast_min]
        refine le_min ?_ ?_
        · rw [div_le_iff₀ hN0] at h3
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right (le_max_left B 1) hN0.le
          nlinarith
        · have e1 := Nat.lt_floor_add_one √(m i:ℝ)
          have e2 : √(m i:ℝ)/(2*max B 1) ≤ √(m i)/2 := by gcongr; linarith
          linarith
      have k3 : (8:ℝ) ≤ N' := by
        refine le_trans ?_ k2
        rw [le_div_iff₀ (by positivity)]; linarith
      have k4 : √(m i:ℝ)/N' ≤ b := by
        refine le_trans ?_ hb1
        rw [div_le_iff₀ (by linarith)]
        rw [div_le_iff₀ (by positivity)] at k2
        linarith
      have k5 : 4 ≤ m i := by
        have : (4:ℝ) ≤ m i := by nlinarith
        exact_mod_cast this
      have k6 := read_order_top k5 (by exact_mod_cast k3) k1 hb2 k4 (a:=b+3) (by omega)
        (by refine le_trans ?_ hb3; linarith)
      refine (earlyRead_antitone (Nat.cast_pos.mp hm0) (min_le_left _ _)).trans (k6.trans ?_)
      refine mul_le_mul_of_nonneg_left (order_ge _ _) ?_
      have := tailTotal_nonneg
      positivity

/-- Theorem 4, uniform order. The common order function is the one of complete draws. -/
theorem read_order_all : ∃ c C : ℝ, 0 < c ∧ ∀ m N : ℕ, 0 < m → 0 < N →
    c*order m N ≤ readCost m N ∧ readCost m N ≤ C*order m N := by
  obtain ⟨c,_,hc,h⟩ := sample_order
  obtain ⟨C,_,hC⟩ := read_order_upper
  exact ⟨c,C,hc,fun m N hm hN => ⟨(h m N hm hN).1.trans (sample_read hm),
    (read_early hm).trans (hC m N hm hN)⟩⟩

#print axioms JointRanks.Reading.sample_order
#print axioms JointRanks.Reading.read_order_all
end JointRanks.Reading
