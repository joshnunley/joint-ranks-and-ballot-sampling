import BudgetLimits
import HeadRule
import RankingLimit

/-! Large samples and large budgets of reads reach the constant of complete rankings. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare
variable {m N : ℕ}

theorem large_block (hm0 : 0 < m) {D : ℝ} (hD : 0 < D) (hD1 : D ≤ 1) {k j : ℕ} (hk0 : 0 < k)
    (hle : 2*k ≤ m) (hDk : D*k ≤ √m) (hN : 2*(√(m:ℝ)+k) ≤ N) :
    Covered N m (altogether N) ((2*D/((j:ℝ)+1)^2 + 40*((j:ℝ)+1)^8/(D^4*k))*√m)
      (ranksIn m k (2*k)) := by
  classical
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk0
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hN' : (0:ℝ) < N := by linarith
  have hN0 : 0 < N := Nat.cast_pos.mp hN'
  let j₀ : Fin N := ⟨0,hN0⟩
  set t := max 1 ⌊√(m:ℝ)/k⌋₊ with ht
  have ht0 : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht0
  have hx : 0 ≤ √(m:ℝ)/k := by positivity
  have hfl : (⌊√(m:ℝ)/k⌋₊:ℝ)*k ≤ √m := by
    have := mul_le_mul_of_nonneg_right (Nat.floor_le hx) hk'.le
    rwa [div_mul_cancel₀ _ hk'.ne'] at this
  have ht1 : (t:ℝ)*k ≤ √m + k := by
    rcases max_choice 1 ⌊√(m:ℝ)/k⌋₊ with h | h
    · rw [ht,h]; push_cast; linarith
    · rw [ht,h]; linarith
  have ht2 : √(m:ℝ) ≤ 2*(t*k) := by
    have h1 : √(m:ℝ)/k ≤ 2*t := by
      have h2 := Nat.lt_floor_add_one (√(m:ℝ)/k)
      have h3 : ((⌊√(m:ℝ)/k⌋₊:ℕ):ℝ) ≤ t := Nat.cast_le.mpr (le_max_right _ _)
      have h4 : (1:ℝ) ≤ t := by exact_mod_cast ht0
      linarith
    rw [div_le_iff₀ hk'] at h1
    linarith
  have hcap : D*(t*k) ≤ √m := by
    rcases max_choice 1 ⌊√(m:ℝ)/k⌋₊ with h | h
    · rw [ht,h]; push_cast; linarith
    · rw [ht,h]
      exact (mul_le_of_le_one_left (by positivity) hD1).trans hfl
  have ht3 : ((t:ℝ)+1)*k ≤ N := by linarith
  have ht4 : (t+1)*k ≤ N := by exact_mod_cast ht3
  have ht5 : t+1 ≤ N := (Nat.le_mul_of_pos_right _ hk0).trans ht4
  obtain ⟨J,hJ1,hJ2⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin N)).erase j₀) (n:=t)
    (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
  have hj0 : j₀ ∉ J := fun h => (mem_erase.mp (hJ1 h)).1 rfl
  have hj1 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hc := one_block (T:=N) (limit:=altogether N) hm0 (by simp [altogether]) (I:=ranksIn m k (2*k))
    (k:=k) (u:=k) (fun r hr => (mem_filter.mp hr).2.1) (by rw [ranksIn_card hle]; omega) hk0 le_rfl
    (j₀:=j₀) (altogether_one hN0 j₀) hj0 (by rw [hJ2]; exact ht0)
    (altogether_allows hj0 (by rw [hJ2]; exact ht4) _)
    (δ:=D/((j:ℝ)+1)^2) (by positivity)
    ((div_le_self hD.le (by nlinarith)).trans hD1)
    (by
      rw [hJ2,mul_assoc]
      refine (mul_le_mul_of_nonneg_right (div_le_self hD.le (by nlinarith)) (by positivity)).trans ?_
      exact hcap)
  refine hc.mono ?_ subset_rfl
  rw [hJ2]
  have h3 : √(m:ℝ)/(t*k^2) ≤ 2/k := by
    rw [div_le_div_iff₀ (by positivity) hk']
    nlinarith
  calc 2*(D/((j:ℝ)+1)^2)*√m + 20*m/((D/((j:ℝ)+1)^2)^4*t*k^2) =
        (2*D/((j:ℝ)+1)^2 + 20*((j:ℝ)+1)^8/D^4*(√m/(t*k^2)))*√m := by
          nth_rewrite 2 [← hss]
          field_simp
    _ ≤ (2*D/((j:ℝ)+1)^2 + 20*((j:ℝ)+1)^8/D^4*(2/k))*√m := by gcongr
    _ = _ := by field_simp; ring

/-- Total number of reads, with constants D, h and η to be chosen. -/
theorem large_upper {D η : ℝ} (hD : 0 < D) (hD1 : D ≤ 1) (hη : 0 < η) (h1 : η ≤ 1)
    {h S : ℕ} (hh : 0 < h) (hS : 0 < S) (hhm : h ≤ m) (hSN : S*h ≤ N) (hDm : 2*(√(m:ℝ)/D) ≤ m)
    (hN : 2*(√(m:ℝ)+√m/D) ≤ N) :
    earlyRead m N ≤ 2*√((m:ℝ)*(V 0+η)) + m/((S:ℝ)*η) +
      ((D+1/(D^4*h))*tailTotal + D)*√m := by
  classical
  have hm0 : 0 < m := hh.trans_le hhm
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hl0 : altogether (T:=N) (m:=m) N fun _ => ∅ := by simp [altogether]
  have hSN' : S ≤ N := (Nat.le_mul_of_pos_right _ hh).trans hSN
  have hhead := online_head (T:=N) (m:=m) (limit:=altogether N) hm0 hη h1 hh hhm hS hSN' (by
    unfold altogether
    have : ∀ j : Fin N, (if j.val < S then univ.filter fun r : Fin m => r.val < h else ∅).card ≤
        if j.val < S then h else 0 := fun j => by
      split
      · have := ranksIn_card (m:=m) (a:=0) hhm
        simp only [ranksIn,Nat.zero_le,true_and,Nat.sub_zero] at this
        rw [this]
      · simp
    refine (sum_le_sum fun j _ => this j).trans ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
    have h2 := ranksIn_card (m:=N) (a:=0) hSN'
    simp only [ranksIn,Nat.zero_le,true_and,Nat.sub_zero] at h2
    rw [h2]; exact hSN)
  obtain ⟨q,hq,hq'⟩ := exists_doublings hh (√(m:ℝ)/D)
  have hmid := doubling_cover (T:=N) (m:=m) (limit:=altogether N) (h:=h) (q:=q)
    (M:=fun j => (D+1/(D^4*h))*tailCost j*√m) fun j hj => by
      have hk := (hq' j hj).le
      have hkc : ((2^j*h:ℕ):ℝ) = 2^j*h := by push_cast; ring
      refine (large_block hm0 hD hD1 (k:=2^j*h) (j:=j) (by positivity) ?_ ?_ ?_).mono ?_ subset_rfl
      · have : 2*((2^j*h:ℕ):ℝ) ≤ m := by rw [hkc]; linarith
        exact_mod_cast this
      · rw [hkc]; rw [le_div_iff₀ hD] at hk; linarith
      · rw [hkc]; linarith
      · refine mul_le_mul_of_nonneg_right ?_ hs.le
        rw [hkc]
        unfold tailCost
        have e1 : 40*((j:ℝ)+1)^8/(D^4*(2^j*h)) = 1/(D^4*h)*(40*((j:ℝ)+1)^8*(1/2)^j) := by
          rw [one_div_pow]; field_simp
        have e2 : 2*D/((j:ℝ)+1)^2 = D*(2/((j:ℝ)+1)^2) := by ring
        rw [e1,e2]
        have p1 : 0 ≤ D*(80*((j:ℝ)+1)^8*(1/2)^j) := by positivity
        have p2 : 0 ≤ 1/(D^4*h)*(2/((j:ℝ)+1)^2) := by positivity
        have p3 : 0 ≤ 1/(D^4*h)*(40*((j:ℝ)+1)^8*(1/2)^j) := by positivity
        linarith
  have htail := Covered.uniform_tail (T:=N) (limit:=altogether N) hm0 hl0 (k:=2^q*h)
    (by positivity) (I:=ranksIn m (2^q*h) m) fun r hr => (mem_filter.mp hr).2.1
  have hall := ((hhead.add hmid subset_rfl).add htail (U:=univ)) fun r _ => by
      simp only [ranksIn,mem_union,mem_filter,mem_univ,true_and]
      have := r.isLt
      omega
  refine (csInf_le (early_below N m _) (hall.factor hm0)).trans ?_
  have c0 : 0 ≤ D+1/(D^4*h) := by positivity
  have c1 : ∑ j ∈ range q, (D+1/(D^4*h))*tailCost j*√(m:ℝ) ≤ (D+1/(D^4*h))*tailTotal*√m := by
    rw [← sum_mul,← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tail_sum q) c0) hs.le
  have c3 : (m:ℝ)/((2^q*h:ℕ):ℝ) ≤ D*√m := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    rw [div_le_iff₀ hD] at hq
    nth_rewrite 1 [← hss]
    calc √(m:ℝ)*√m ≤ √m*(2^q*h*D) := mul_le_mul_of_nonneg_left hq hs.le
      _ = _ := by ring
  linarith

#print axioms JointRanks.Reading.large_upper
end JointRanks.Reading
