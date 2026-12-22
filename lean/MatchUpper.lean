import DeepCover
import SampleLimits

/-! An upper bound when every draw reveals at most d positions. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {m T d : ℕ}

theorem perDraw_none : perDraw d (fun _ : Fin T => (∅ : Finset (Fin m))) := fun _ => by simp

theorem perDraw_one (hd : 0 < d) (j₀ : Fin T) (r : Fin m) :
    perDraw d fun i => if i = j₀ then {r} else ∅ := fun i => by
  dsimp only
  split
  · rw [card_singleton]; omega
  · simp

theorem perDraw_allows {u : ℕ} (hu : u ≤ d) (I : Finset (Fin m)) (j₀ : Fin T)
    (J : Finset (Fin T)) : allows (perDraw d) I u j₀ J := fun S hS j => by
  dsimp only
  split
  · exact (hS j).2.trans_le hu
  · simp

/-- A block read through windows of u positions on up to √m/u further draws. -/
theorem window_block (hm : 4 ≤ m) (hT : 2 ≤ T) {k u : ℕ} (hu0 : 0 < u) (hud : u ≤ d) (huk : u ≤ k)
    (hk : (k:ℝ) ≤ √m) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Covered T m (perDraw d) ((2*δ + 40/δ^4*(√(m:ℝ)/T/u^2 + 1/u))*√m) (ranksIn m k (2*k)) := by
  classical
  have hm0 : 0 < m := by omega
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hs2 : 2 ≤ √(m:ℝ) := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by exact_mod_cast hm)
  let j₀ : Fin T := ⟨0,by omega⟩
  have hk0 : 0 < k := hu0.trans_le huk
  have hle : 2*k ≤ m := by
    have : 2*(k:ℝ) ≤ m := by rw [← hss]; exact mul_le_mul hs2 hk (Nat.cast_nonneg _) hs.le
    exact_mod_cast this
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr hu0
  have hum : (u:ℝ) ≤ √m := (Nat.cast_le.mpr huk).trans hk
  obtain ⟨ht0,ht1,ht2⟩ := probe_count hu0 hT hum
  set t := min (T-1) ⌊√(m:ℝ)/u⌋₊
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht0
  obtain ⟨J,hJ1,hJ2⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin T)).erase j₀) (n:=t)
    (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; exact min_le_left _ _)
  have hj0 : j₀ ∉ J := fun h => (mem_erase.mp (hJ1 h)).1 rfl
  have hc := one_block (T:=T) (limit:=perDraw d) hm0 perDraw_none (I:=ranksIn m k (2*k)) (k:=k)
    (u:=u) (fun r hr => (mem_filter.mp hr).2.1) (by rw [ranksIn_card hle]; omega) hu0 huk
    (j₀:=j₀) (perDraw_one (hu0.trans_le hud) j₀) hj0 (by rw [hJ2]; exact ht0)
    (perDraw_allows hud _ _ _) hδ hδ1
    (by rw [hJ2,mul_assoc]; exact (mul_le_of_le_one_left (by positivity) hδ1).trans ht1)
  refine hc.mono ?_ subset_rfl
  rw [hJ2]
  calc 2*δ*√m + 20*m/(δ^4*t*u^2) = (2*δ + 20/δ^4*(√m/(t*u^2)))*√m := by
        nth_rewrite 2 [← hss]
        field_simp
    _ ≤ (2*δ + 20/δ^4*(2*(√(m:ℝ)/T/u^2 + 1/u)))*√m := by gcongr
    _ = _ := by ring

theorem square_sum (q : ℕ) : ∑ j ∈ range q, 2/((j:ℝ)+1)^2 ≤ tailTotal := by
  refine (sum_le_sum fun j _ => ?_).trans (tailCost_summable.sum_le_tsum _ fun j _ => tailCost_nonneg j)
  unfold tailCost
  have : 0 ≤ 80*((j:ℝ)+1)^8*(1/2)^j := by positivity
  linarith

/-- Every range of ranks with explicit parameters. -/
theorem match_upper (hm : 4 ≤ m) (hT : 2 ≤ T) {h u s a t : ℕ} (hh : 0 < h)
    (hR : √(m:ℝ)/T ≤ (h:ℝ)^2) (hhu : h ≤ u) (hud : u ≤ d) (hum : 2*(u:ℝ) ≤ √m) (ha0 : 0 < a)
    (ha : √(m:ℝ) ≤ 2^a) (ht0 : 0 < t) (htT : t+1 ≤ T) {E : ℝ} (hE : 0 < E)
    (hcap : (t:ℝ)*u*E ≤ a*m) (hdeep : 4*(a:ℝ)^2*m ≤ 2^s*E^2) :
    earlyDraw m T d ≤ √((m:ℝ)*H h) + (2*tailTotal+1)*√m +
      40*(s:ℝ)^9*(√(m:ℝ)/T/u^2 + 1/u)*√m + (3*E + 4*(a:ℝ)^2*m^2/(t*u^2*E^2)) := by
  classical
  have hm0 : 0 < m := by omega
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hu0 : 0 < u := hh.trans_le hhu
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr hu0
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hT' : (0:ℝ) < T := Nat.cast_pos.mpr (by omega)
  let j₀ : Fin T := ⟨0,by omega⟩
  -- entire blocks
  obtain ⟨q₁,hq1,hq1'⟩ := exists_doublings hh (u:ℝ)
  have c1 := doubling_cover (T:=T) (m:=m) (limit:=perDraw d) (h:=h) (q:=q₁)
    (M:=fun j => tailCost j*√m) fun j hj => by
      set k := 2^j*h with hkdef
      have hk0 : 0 < k := by positivity
      have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk0
      have hku : (k:ℝ) ≤ u := by
        have := (hq1' j hj).le
        rw [hkdef]; push_cast; exact this
      refine (window_block hm hT hk0 ((Nat.cast_le.mp hku).trans hud) le_rfl (by linarith)
        (δ:=1/((j:ℝ)+1)^2) (by positivity) ?_).mono ?_ subset_rfl
      · rw [div_le_one (by positivity)]
        nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      · refine mul_le_mul_of_nonneg_right ?_ hs.le
        have hkj : (2:ℝ)^j ≤ k := by
          rw [hkdef]; push_cast
          exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hh)
        have h1 : √(m:ℝ)/T/k^2 ≤ (1/2)^j := by
          rw [div_le_iff₀ (by positivity)]
          refine hR.trans ?_
          have : (k:ℝ)^2 = (2^j)^2*(h:ℝ)^2 := by rw [hkdef]; push_cast; ring
          rw [this]
          have h2 : (1:ℝ) ≤ (1/2)^j*(2^j)^2 := by
            rw [sq,← mul_assoc,← mul_pow]
            norm_num
            exact one_le_pow₀ (by norm_num)
          calc (h:ℝ)^2 ≤ ((1/2)^j*(2^j)^2)*(h:ℝ)^2 := le_mul_of_one_le_left (by positivity) h2
            _ = _ := by ring
        have h2 : 1/(k:ℝ) ≤ (1/2)^j := by
          rw [one_div_pow]
          exact one_div_le_one_div_of_le (by positivity) hkj
        calc 2*(1/((j:ℝ)+1)^2) + 40/(1/((j:ℝ)+1)^2)^4*(√(m:ℝ)/T/k^2+1/k) =
              2/((j:ℝ)+1)^2 + 40*((j:ℝ)+1)^8*(√(m:ℝ)/T/k^2+1/k) := by field_simp
          _ ≤ 2/((j:ℝ)+1)^2 + 40*((j:ℝ)+1)^8*((1/2)^j+(1/2)^j) := by gcongr
          _ = _ := by unfold tailCost; ring
  set k₁ := 2^q₁*h
  have hk1 : 0 < k₁ := by positivity
  have huk : u ≤ k₁ := by
    have : (u:ℝ) ≤ k₁ := by unfold k₁; push_cast; exact hq1
    exact_mod_cast this
  -- windows
  obtain ⟨q',hq',hq''⟩ := exists_doublings hk1 √(m:ℝ)
  set q₂ := min s q'
  set X := √(m:ℝ)/T/u^2 + 1/u with hX
  have hX0 : 0 ≤ X := by positivity
  have c2 := doubling_cover (T:=T) (m:=m) (limit:=perDraw d) (h:=k₁) (q:=q₂)
    (M:=fun j => (2/((j:ℝ)+1)^2 + 40*(s:ℝ)^8*X)*√m) fun j hj => by
      have hjs : j < s := hj.trans_le (min_le_left _ _)
      have hjq : j < q' := hj.trans_le (min_le_right _ _)
      have hj1 : (j:ℝ)+1 ≤ s := by exact_mod_cast hjs
      refine (window_block hm hT hu0 hud (k:=2^j*k₁) (huk.trans (Nat.le_mul_of_pos_left _
        (by positivity))) (by push_cast; exact (hq'' j hjq).le) (δ:=1/((j:ℝ)+1)^2) (by positivity)
        ?_).mono ?_ subset_rfl
      · rw [div_le_one (by positivity)]
        nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      · refine mul_le_mul_of_nonneg_right ?_ hs.le
        calc 2*(1/((j:ℝ)+1)^2) + 40/(1/((j:ℝ)+1)^2)^4*X =
              2/((j:ℝ)+1)^2 + 40*((j:ℝ)+1)^8*X := by field_simp
          _ ≤ _ := by gcongr
  set k₂ := 2^q₂*k₁
  have hk2 : 0 < k₂ := by positivity
  -- one random block
  obtain ⟨q₃,hq3,hq3'⟩ := exists_doublings hk2 √(m:ℝ)
  have c3 : Covered T m (perDraw d) (3*E + 4*(a:ℝ)^2*m^2/(t*u^2*E^2)) (ranksIn m k₂ (2^q₃*k₂)) := by
    rcases Nat.eq_zero_or_pos q₃ with h0 | h0
    · refine empty_cover (by positivity) fun r hr => ?_
      have := (mem_filter.mp hr).2
      rw [h0] at this
      simp at this
      omega
    have hlt : (k₂:ℝ) < √m := by simpa using hq3' 0 h0
    have hq2s : q₂ = s := by
      rcases min_choice s q' with h | h
      · exact h
      · exfalso
        have : √(m:ℝ) ≤ k₂ := by
          have : q₂ = q' := h
          unfold k₂; rw [this]; push_cast; exact hq'
        linarith
    have hqa : q₃ ≤ a := by
      by_contra hlt
      push Not at hlt
      have h1 := hq3' a hlt
      have : (2:ℝ)^a ≤ 2^a*k₂ := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hk2)
      linarith
    obtain ⟨J,hJ1,hJ2⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin T)).erase j₀) (n:=t)
      (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
    have hj0 : j₀ ∉ J := fun h => (mem_erase.mp (hJ1 h)).1 rfl
    have := deep_cover (T:=T) (limit:=perDraw d) hm perDraw_none (h:=k₂) (q:=q₃)
      (fun j hj => (hq3' j hj).le) hu0 (huk.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (perDraw_one (hu0.trans_le hud) j₀) (J:=J) hj0 (by rw [hJ2]; exact ht0)
      (fun I => perDraw_allows hud _ _ _) (A:=a) (by exact_mod_cast hqa) hE
      (by rw [hJ2]; exact hcap)
      (by
        have h1 : (2:ℝ)^s*u ≤ k₂ := by
          have : (u:ℝ) ≤ k₁ := by exact_mod_cast huk
          unfold k₂; rw [hq2s]; push_cast; gcongr
        calc 4*(a:ℝ)^2*u*m = 4*(a:ℝ)^2*m*u := by ring
          _ ≤ 2^s*E^2*u := by gcongr
          _ = 2^s*u*E^2 := by ring
          _ ≤ _ := by gcongr)
    rwa [hJ2] at this
  have htail := Covered.uniform_tail (T:=T) (limit:=perDraw d) hm0 perDraw_none (k:=2^q₃*k₂)
    (by positivity) (I:=ranksIn m (2^q₃*k₂) m) fun r hr => (mem_filter.mp hr).2.1
  have hhead := head_cover (T:=T) (limit:=perDraw d) hm0 perDraw_none j₀
    (perDraw_one (hu0.trans_le hud) j₀) h
  have hall := ((((hhead.add c1 subset_rfl).add c2 subset_rfl).add c3 subset_rfl).add
    htail (U:=univ)) fun r _ => by
      simp only [ranksIn,mem_union,mem_filter,mem_univ,true_and]
      have := r.isLt
      omega
  refine (csInf_le (early_below T m _) (hall.factor hm0)).trans ?_
  have d1 : ∑ j ∈ range q₁, tailCost j*√(m:ℝ) ≤ tailTotal*√m := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (tailCost_summable.sum_le_tsum _ fun j _ => tailCost_nonneg j) hs.le
  have d2 : ∑ j ∈ range q₂, (2/((j:ℝ)+1)^2 + 40*(s:ℝ)^8*X)*√m ≤
      (tailTotal + 40*(s:ℝ)^9*X)*√m := by
    rw [← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (add_le_add (square_sum q₂) ?_) hs.le
    have : (q₂:ℝ) ≤ s := Nat.cast_le.mpr (min_le_left _ _)
    calc (q₂:ℝ)*(40*(s:ℝ)^8*X) ≤ s*(40*(s:ℝ)^8*X) := by gcongr
      _ = _ := by ring
  have d3 : (m:ℝ)/((2^q₃*k₂:ℕ):ℝ) ≤ √m := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nth_rewrite 1 [← hss]
    exact mul_le_mul_of_nonneg_left hq3 hs.le
  linarith

#print axioms JointRanks.Reading.match_upper
end JointRanks.Reading
