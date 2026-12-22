import MatchUpper
import BudgetUpper

/-! Ranks between two powers of log m cost a small multiple of √m. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real Filter
variable {m T d : ℕ}

theorem middle_sum {a : ℝ} (ha : 0 < a) (q h : ℕ) (hh : 0 < h) (hd : 0 < d) :
    ∑ j ∈ range q, (2*(a/((j:ℝ)+1)^2) + 40/(a/((j:ℝ)+1)^2)^4*(2*(1/(2^j*(h:ℝ)) + 1/d))) ≤
      a*tailTotal + tailTotal/(a^4*h) + 80*(q:ℝ)^9/(a^4*d) := by
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h1 (j : ℕ) (hj : j ∈ range q) :
      2*(a/((j:ℝ)+1)^2) + 40/(a/((j:ℝ)+1)^2)^4*(2*(1/(2^j*(h:ℝ)) + 1/d)) ≤
        a*tailCost j + 1/(a^4*h)*tailCost j + 80*(q:ℝ)^8/(a^4*d) := by
    have hjq : (j:ℝ)+1 ≤ q := by exact_mod_cast mem_range.mp hj
    have h2 : 0 ≤ 80*((j:ℝ)+1)^8*(1/2)^j := by positivity
    have h3 : 0 ≤ 2/((j:ℝ)+1)^2 := by positivity
    have e : 2*(a/((j:ℝ)+1)^2) + 40/(a/((j:ℝ)+1)^2)^4*(2*(1/(2^j*(h:ℝ)) + 1/d)) =
        a*(2/((j:ℝ)+1)^2) + 1/(a^4*h)*(80*((j:ℝ)+1)^8*(1/2)^j) + 80*((j:ℝ)+1)^8/(a^4*d) := by
      rw [one_div_pow]; field_simp; ring
    rw [e]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ ha.le)
      (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by gcongr)
    all_goals unfold tailCost; linarith
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  have h2 := tail_sum q
  calc _ ≤ a*tailTotal+1/(a^4*h)*tailTotal+q*(80*(q:ℝ)^8/(a^4*d)) := by gcongr
    _ = _ := by ring

theorem middle_cover (hm : 4 ≤ m) (hT : 2 ≤ T) (hTm : √(m:ℝ) ≤ T) {h J : ℕ} (hh : 0 < h)
    (hd : 0 < d) (hJ : (J:ℝ) ≤ √m) {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Covered T m (perDraw d) ((a*tailTotal + tailTotal/(a^4*h) + 80*(1+2*log J)^9/(a^4*d))*√m)
      (ranksIn m h J) := by
  have hs : 0 ≤ √(m:ℝ) := sqrt_nonneg _
  have htt : 0 ≤ tailTotal := tsum_nonneg tailCost_nonneg
  rcases le_or_gt J h with hJh | hJh
  · refine empty_cover ?_ fun r hr => ?_
    · have : 0 ≤ log (J:ℝ) := log_natCast_nonneg J
      positivity
    · have := (mem_filter.mp hr).2; omega
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hJ1 : (1:ℝ) ≤ J := hh'.trans (Nat.cast_le.mpr hJh.le)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨q,hq,hq'⟩ := exists_doublings hh (J:ℝ)
  have hql : (q:ℝ) ≤ 1+2*log J := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · rw [h0]; have := log_natCast_nonneg J; push_cast; linarith
    have h1 := hq' (q-1) (Nat.sub_lt h0 one_pos)
    have h2 : (2:ℝ)^(q-1) ≤ J := (le_mul_of_one_le_right (by positivity) hh').trans h1.le
    have h3 := log_le_log (by positivity) h2
    rw [log_pow,Nat.cast_sub h0,Nat.cast_one] at h3
    have h4 : (1:ℝ)/2 ≤ log 2 := by have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    have h5 : (0:ℝ) ≤ q-1 := by
      have : (1:ℝ) ≤ q := by exact_mod_cast h0
      linarith
    nlinarith
  have hc := doubling_cover (T:=T) (m:=m) (limit:=perDraw d) (h:=h) (q:=q)
    (M:=fun j => (2*(a/((j:ℝ)+1)^2) + 40/(a/((j:ℝ)+1)^2)^4*(2*(1/(2^j*(h:ℝ)) + 1/d)))*√m)
    fun j hj => by
      have hk0 : 0 < 2^j*h := by positivity
      have hkJ : ((2^j*h:ℕ):ℝ) ≤ √m := by push_cast; exact (hq' j hj).le.trans hJ
      have hu0 : 0 < min (2^j*h) d := lt_min hk0 hd
      have hu' : (1:ℝ) ≤ (min (2^j*h) d:ℕ) := by exact_mod_cast hu0
      have hj1 : (1:ℝ) ≤ ((j:ℝ)+1)^2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      refine (window_block hm hT hu0 (min_le_right _ _) (min_le_left _ _) hkJ
        (δ:=a/((j:ℝ)+1)^2) (by positivity) ((div_le_self ha.le hj1).trans ha1)).mono ?_ subset_rfl
      refine mul_le_mul_of_nonneg_right ?_ hs
      have hT0 : (0:ℝ) < T := Nat.cast_pos.mpr (by omega)
      have h1 : √(m:ℝ)/T/((min (2^j*h) d:ℕ):ℝ)^2 ≤ 1/((min (2^j*h) d:ℕ):ℝ) := by
        have h2 : √(m:ℝ)/T ≤ 1 := (div_le_one hT0).mpr hTm
        refine div_le_div₀ zero_le_one h2 (by linarith) ?_
        nlinarith
      have h2 : 1/((min (2^j*h) d:ℕ):ℝ) ≤ 1/(2^j*(h:ℝ)) + 1/d := by
        have p1 : 0 ≤ 1/(2^j*(h:ℝ)) := by positivity
        have p2 : 0 ≤ 1/(d:ℝ) := by positivity
        rcases min_choice (2^j*h) d with e | e <;> rw [e]
        · push_cast; linarith
        · linarith
      gcongr
      linarith
  rw [← sum_mul] at hc
  refine hc.mono (mul_le_mul_of_nonneg_right ((middle_sum ha q h hh hd).trans ?_) hs) fun r hr => ?_
  · gcongr
  · simp only [ranksIn,mem_filter,mem_univ,true_and] at hr ⊢
    refine ⟨hr.1,hr.2.trans_le ?_⟩
    exact_mod_cast hq

theorem middle_growth (c : ℝ) (hc : 0 < c) : ∀ᶠ m : ℕ in atTop,
    4 ≤ m ∧ 1 ≤ log (m:ℝ) ∧ (⌈(log (m:ℝ))^10⌉₊:ℝ) ≤ √m ∧
      (∀ d : ℕ, log (m:ℝ) ≤ (d:ℝ)^4 → (1+2*log ⌈(log (m:ℝ))^10⌉₊)^9 ≤ c*d) ∧
      2+10*log (log (m:ℝ)) ≤ c*√(log m) := by
  have hm : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := tendsto_sqrt_atTop.comp hm
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop := tendsto_log_atTop.comp hm
  have h1 : ∀ᶠ m : ℕ in atTop, (log (m:ℝ))^10 ≤ √m/2 := by
    have h1 := (isLittleO_log_rpow_rpow_atTop 10 (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
    have h2 := (h1.comp hm).eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))
    filter_upwards [h2,hs.eventually_ge_atTop 1] with m h2 h3
    simp only [Function.comp_apply,← sqrt_eq_rpow] at h2
    rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,rpow_natCast,div_lt_iff₀ (by linarith)] at h2
    linarith
  have h2 : ∀ᶠ m : ℕ in atTop, (23*log (log (m:ℝ)))^9 ≤ c*(log (m:ℝ))^((1:ℝ)/4) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop 9 (show (0:ℝ) < 1/4 by norm_num)).tendsto_div_nhds_zero
    have h2 := (h1.comp hL).eventually (gt_mem_nhds (show 0 < c/23^9 by positivity))
    filter_upwards [h2,hL.eventually_ge_atTop 1] with m h2 h3
    simp only [Function.comp_apply] at h2
    have h4 : 0 < (log (m:ℝ))^((1:ℝ)/4) := rpow_pos_of_pos (by linarith) _
    rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num,rpow_natCast,div_lt_iff₀ h4] at h2
    rw [mul_pow]
    calc _ ≤ 23^9*(c/23^9*(log (m:ℝ))^((1:ℝ)/4)) := by gcongr
      _ = _ := by ring
  have h3 : ∀ᶠ m : ℕ in atTop, 12*log (log (m:ℝ)) ≤ c*√(log m) := by
    have h1 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero
    have h2 := (h1.comp hL).eventually (gt_mem_nhds (show 0 < c/12 by positivity))
    filter_upwards [h2,hL.eventually_ge_atTop 1] with m h2 h3
    simp only [Function.comp_apply,← sqrt_eq_rpow] at h2
    rw [div_lt_iff₀ (sqrt_pos.mpr (by linarith))] at h2
    linarith
  have h4 : ∀ᶠ m : ℕ in atTop, 1 ≤ log (log (m:ℝ)) := (tendsto_log_atTop.comp hL).eventually_ge_atTop 1
  filter_upwards [h1,h2,h3,h4,hs.eventually_ge_atTop 2,hL.eventually_ge_atTop 1]
    with m h1 h2 h3 h4 h5 h6
  have hL0 : 0 < log (m:ℝ) := by linarith
  have hc1 : (⌈(log (m:ℝ))^10⌉₊:ℝ) < (log (m:ℝ))^10+1 := Nat.ceil_lt_add_one (by positivity)
  have hp : (1:ℝ) ≤ (log (m:ℝ))^10 := one_le_pow₀ h6
  refine ⟨?_,h6,by linarith,fun d hd => ?_,by linarith⟩
  · have : (4:ℝ) ≤ m := by
      have := mul_self_sqrt (Nat.cast_nonneg m : (0:ℝ) ≤ m); nlinarith
    exact_mod_cast this
  · have h7 : log (⌈(log (m:ℝ))^10⌉₊:ℝ) ≤ log 2+10*log (log m) := by
      have h8 : (⌈(log (m:ℝ))^10⌉₊:ℝ) ≤ 2*(log (m:ℝ))^10 := by linarith
      have h9 := log_le_log (lt_of_lt_of_le (by positivity) (Nat.le_ceil _)) h8
      rwa [log_mul (by norm_num) (by positivity),log_pow] at h9
    have h8 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    have h9 : 0 ≤ log (⌈(log (m:ℝ))^10⌉₊:ℝ) := log_natCast_nonneg _
    have h10 : (log (m:ℝ))^((1:ℝ)/4) ≤ d := by
      have h11 := rpow_le_rpow hL0.le hd (show (0:ℝ) ≤ 1/4 by norm_num)
      refine h11.trans_eq ?_
      rw [← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)]; norm_num
    calc _ ≤ (23*log (log (m:ℝ)))^9 := pow_le_pow_left₀ (by linarith) (by linarith) 9
      _ ≤ c*(log (m:ℝ))^((1:ℝ)/4) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left h10 hc.le

/-- Middle ranks cost at most ε√m when many positions can be read. -/
theorem middle_small {ε : ℝ} (hε : 0 < ε) : ∃ H₀ : ℕ, 0 < H₀ ∧ ∀ᶠ m : ℕ in atTop,
    ∀ T d h : ℕ, 2 ≤ T → √(m:ℝ) ≤ T → H₀ ≤ h → 0 < d → log (m:ℝ) ≤ (d:ℝ)^4 →
      Covered T m (perDraw d) (ε*√m) (ranksIn m h ⌈(log (m:ℝ))^10⌉₊) := by
  have htt : 0 ≤ tailTotal := tsum_nonneg tailCost_nonneg
  set a := min 1 (ε/(3*(tailTotal+1))) with ha
  have ha0 : 0 < a := lt_min one_pos (by positivity)
  have h1 : a*tailTotal ≤ ε/3 := by
    calc _ ≤ ε/(3*(tailTotal+1))*(tailTotal+1) :=
          mul_le_mul (min_le_right _ _) (by linarith) htt (by positivity)
      _ = _ := by field_simp
  refine ⟨⌈3*tailTotal/(a^4*ε)⌉₊+1,Nat.succ_pos _,?_⟩
  filter_upwards [middle_growth (ε*a^4/240) (by positivity)] with m hm
  obtain ⟨g1,_,g3,g4,_⟩ := hm
  intro T d h hT hTm hH hd hdl
  have hh : 0 < h := by omega
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  refine (middle_cover g1 hT hTm hh hd g3 ha0 (min_le_left _ _)).mono ?_ subset_rfl
  refine mul_le_mul_of_nonneg_right ?_ (sqrt_nonneg _)
  have h2 : tailTotal/(a^4*h) ≤ ε/3 := by
    have h3 : 3*tailTotal/(a^4*ε) ≤ h := by
      refine (Nat.le_ceil _).trans ?_
      have : (⌈3*tailTotal/(a^4*ε)⌉₊:ℝ)+1 ≤ h := by exact_mod_cast hH
      linarith
    rw [div_le_iff₀ (by positivity)] at h3 ⊢
    linarith
  have h3 : 80*(1+2*log ⌈(log (m:ℝ))^10⌉₊)^9/(a^4*d) ≤ ε/3 := by
    have h4 := g4 d hdl
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ 80*(ε*a^4/240*d) := by gcongr
      _ = _ := by ring
  linarith

#print axioms JointRanks.Reading.middle_small
end JointRanks.Reading
