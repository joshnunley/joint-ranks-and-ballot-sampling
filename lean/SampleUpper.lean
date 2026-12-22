import OneBlock
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-! The upper bound for T complete draws. A harmonic choice covers the first
ranks, doubling blocks with matches cover the next ones, and uniform choice
covers the ranks past the square root of the number of candidates. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {T m : ℕ} {limit : Asked T m → Prop}

def ranksIn (m a b : ℕ) : Finset (Fin m) := univ.filter fun r => a ≤ r.val ∧ r.val < b

theorem ranksIn_card {a b : ℕ} (hb : b ≤ m) : (ranksIn m a b).card = b - a := by
  rw [← Nat.card_Ico,← card_map Fin.valEmbedding]
  congr 1
  ext i
  simp only [ranksIn,mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply,mem_Ico]
  exact ⟨fun ⟨r,hr,he⟩ => he ▸ hr,fun hi => ⟨⟨i,hi.2.trans_le hb⟩,hi,rfl⟩⟩

theorem ranksIn_harmonic (a b : ℕ) :
    harmonicMass (ranksIn m a b) ≤ ∑ i ∈ Ico a b, 1/((i:ℝ)+1) := by
  unfold harmonicMass
  refine (sum_map (ranksIn m a b) Fin.valEmbedding fun i : ℕ => 1/((i:ℝ)+1)).symm.trans_le
    (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
  intro i hi
  obtain ⟨r,hr,rfl⟩ := mem_map.mp hi
  exact mem_Ico.mpr (mem_filter.mp hr).2

/-- A single harmonic read covers any interval of ranks. -/
theorem interval_cover (hm : 0 < m) (h0 : limit fun _ => ∅) (j₀ : Fin T)
    (h1 : ∀ r : Fin m, limit fun i => if i = j₀ then {r} else ∅) (a b : ℕ) :
    Covered T m limit √((m:ℝ) * ∑ i ∈ Ico a b, 1/((i:ℝ)+1)) (ranksIn m a b) := by
  rcases (ranksIn m a b).eq_empty_or_nonempty with he | he
  · rw [he]
    refine ⟨Empty,inferInstance,fun _ => 0,fun e => e.elim,fun e => e.elim,fun e => e.elim,
      by rw [univ_eq_empty,sum_empty]; exact sqrt_nonneg _,?_⟩
    intro n _ P u _ a
    simp [part]
  · exact (Covered.harmonic hm h0 j₀ h1 he).mono
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (ranksIn_harmonic a b) (Nat.cast_nonneg _)))
      subset_rfl

theorem head_cover (hm : 0 < m) (h0 : limit fun _ => ∅) (j₀ : Fin T)
    (h1 : ∀ r : Fin m, limit fun i => if i = j₀ then {r} else ∅) (h : ℕ) :
    Covered T m limit √((m:ℝ) * H h) (ranksIn m 0 h) := by
  have := interval_cover hm h0 j₀ h1 0 h
  rwa [← range_eq_Ico] at this

theorem harmonic_upper (hm : 0 < m) (h0 : limit fun _ => ∅) (j₀ : Fin T)
    (h1 : ∀ r : Fin m, limit fun i => if i = j₀ then {r} else ∅) {h : ℕ} (hh : 0 < h) :
    preset T m limit ≤ √((m:ℝ) * H h) + m/h := by
  have hc := (head_cover hm h0 j₀ h1 h).add
    (Covered.uniform_tail (T:=T) (limit:=limit) hm h0 hh (I:=ranksIn m h m)
      fun r hr => (mem_filter.mp hr).2.1) (U:=univ) fun r _ => by
    simp only [ranksIn,mem_union,mem_filter,mem_univ,true_and]
    have := r.isLt
    omega
  exact csInf_le (early_below T m limit) (hc.factor hm)

def tailCost (j : ℕ) : ℝ := 2/((j:ℝ)+1)^2 + 80*((j:ℝ)+1)^8*(1/2)^j

theorem tailCost_nonneg (j : ℕ) : 0 ≤ tailCost j := by unfold tailCost; positivity

theorem tailCost_summable : Summable tailCost := by
  have h1 : Summable fun j : ℕ => 2/((j:ℝ)+1)^2 := by
    have := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by norm_num))
    refine (this.mul_left 2).congr fun j => ?_
    push_cast; ring
  have h2 : Summable fun j : ℕ => 80*((j:ℝ)+1)^8*(1/2)^j := by
    have := (summable_nat_add_iff 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 8 (r:=1/2) (by norm_num))
    refine (this.mul_left 160).congr fun j => ?_
    push_cast; rw [pow_succ]; ring
  exact h1.add h2

def tailTotal : ℝ := ∑' j, tailCost j

theorem exists_doublings {h : ℕ} (hh : 0 < h) (x : ℝ) :
    ∃ q : ℕ, x ≤ 2^q * (h:ℝ) ∧ ∀ j < q, 2^j * (h:ℝ) < x := by
  classical
  have hex : ∃ q : ℕ, x ≤ 2^q * (h:ℝ) := by
    obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt x (one_lt_two)
    refine ⟨q,hq.le.trans (le_mul_of_one_le_right (by positivity) ?_)⟩
    exact_mod_cast hh
  exact ⟨Nat.find hex,Nat.find_spec hex,fun j hj => not_le.mp (Nat.find_min hex hj)⟩

theorem probe_count {m T k : ℕ} (hk : 0 < k) (hT : 2 ≤ T) (hkm : (k:ℝ) ≤ √m) :
    let t := min (T-1) ⌊√(m:ℝ)/k⌋₊
    0 < t ∧ (t:ℝ)*k ≤ √m ∧ √(m:ℝ)/(t*k^2) ≤ 2*(√m/T/k^2 + 1/k) := by
  intro t
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have hs : 0 < √(m:ℝ) := hk'.trans_le hkm
  have h1 : 1 ≤ √(m:ℝ)/k := (one_le_div hk').mpr hkm
  have hf : 1 ≤ ⌊√(m:ℝ)/k⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have ht : 0 < t := lt_min (by omega) hf
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hT' : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  refine ⟨ht,?_,?_⟩
  · have : (t:ℝ) ≤ √m/k := (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
    exact (le_div_iff₀ hk').mp this
  · have h2 : 1/(t:ℝ) ≤ 2/T + 2*k/√m := by
      rcases min_choice (T-1) ⌊√(m:ℝ)/k⌋₊ with h | h
      · have : (T:ℝ) ≤ 2*t := by
          have : T ≤ 2*t := by change t = _ at h; omega
          exact_mod_cast this
        have h3 : 1/(t:ℝ) ≤ 2/T := by
          rw [div_le_div_iff₀ ht' hT']; linarith
        have : 0 ≤ 2*k/√(m:ℝ) := by positivity
        linarith
      · have h4 := Nat.lt_floor_add_one (√(m:ℝ)/k)
        have h5 : √(m:ℝ)/k ≤ 2*t := by
          change t = _ at h
          rw [← h] at h4
          have : (1:ℝ) ≤ t := by exact_mod_cast ht
          linarith
        have h3 : 1/(t:ℝ) ≤ 2*k/√m := by
          rw [div_le_div_iff₀ ht' hs]
          rw [div_le_iff₀ hk'] at h5
          linarith
        have : 0 ≤ 2/(T:ℝ) := by positivity
        linarith
    calc √(m:ℝ)/(t*k^2) = √m/k^2 * (1/t) := by field_simp
      _ ≤ √m/k^2 * (2/T + 2*k/√m) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp

/-- Doubling blocks from h up to the square root cost a fixed multiple of it. -/
theorem sample_upper (hm : 4 ≤ m) (hT : 2 ≤ T) {h : ℕ} (hh : 0 < h)
    (hR : √(m:ℝ)/T ≤ (h:ℝ)^2) (hl : ∀ S : Asked T m, limit S) :
    preset T m limit ≤ √((m:ℝ) * H h) + (tailTotal+1) * √m := by
  classical
  have hm0 : 0 < m := by omega
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hs2 : 2 ≤ √(m:ℝ) := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by exact_mod_cast hm)
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  let j₀ : Fin T := ⟨0,by omega⟩
  obtain ⟨q,hq,hq'⟩ := exists_doublings hh √(m:ℝ)
  have hblock (j : ℕ) (hj : j ∈ range q) :
      Covered T m limit (tailCost j * √m) (ranksIn m (2^j*h) (2*(2^j*h))) := by
    set k := 2^j*h with hkdef
    have hk0 : 0 < k := by positivity
    have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk0
    have hkm : (k:ℝ) ≤ √m := by
      have := (hq' j (mem_range.mp hj)).le
      rw [hkdef]; push_cast; exact this
    have hle : 2*k ≤ m := by
      have : 2*(k:ℝ) ≤ m := by rw [← hss]; exact mul_le_mul hs2 hkm hk'.le hs.le
      exact_mod_cast this
    obtain ⟨ht0,ht1,ht2⟩ := probe_count hk0 hT hkm
    set t := min (T-1) ⌊√(m:ℝ)/k⌋₊
    have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht0
    obtain ⟨J,hJ1,hJ2⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin T)).erase j₀) (n:=t)
      (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; exact min_le_left _ _)
    have hj0 : j₀ ∉ J := fun h => (mem_erase.mp (hJ1 h)).1 rfl
    have hc := one_block (T:=T) (limit:=limit) hm0 (hl _) (I:=ranksIn m k (2*k)) (k:=k) (u:=k)
      (fun r hr => (mem_filter.mp hr).2.1) (by rw [ranksIn_card hle]; omega) hk0 le_rfl
      (j₀:=j₀) (fun _ => hl _) hj0 (by rw [hJ2]; exact ht0) (fun _ _ => hl _)
      (δ:=1/((j:ℝ)+1)^2) (by positivity)
      (by rw [div_le_one (by positivity)]
          nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
      (by
        rw [hJ2,mul_assoc]
        refine (mul_le_of_le_one_left (by positivity) ?_).trans ht1
        rw [div_le_one (by positivity)]
        nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
    refine hc.mono ?_ subset_rfl
    rw [hJ2]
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
    have h3 : √(m:ℝ)/(t*k^2) ≤ 4*(1/2)^j := by linarith
    calc 2*(1/((j:ℝ)+1)^2)*√m + 20*m/((1/((j:ℝ)+1)^2)^4*t*k^2) =
          (2/((j:ℝ)+1)^2 + 20*((j:ℝ)+1)^8*(√m/(t*k^2)))*√m := by
            nth_rewrite 2 [← hss]
            field_simp
      _ ≤ (2/((j:ℝ)+1)^2 + 20*((j:ℝ)+1)^8*(4*(1/2)^j))*√m := by gcongr
      _ = _ := by unfold tailCost; ring
  have hmid := Covered.sum (range q) (U:=ranksIn m h (2^q*h)) hblock fun r hr => by
    obtain ⟨h1,h2⟩ := (mem_filter.mp hr).2
    have : ∃ j, r.val < 2^(j+1)*h := ⟨q,h2.trans_le (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ q)))⟩
    classical
    have hf := Nat.find_spec this
    refine ⟨Nat.find this,?_,?_⟩
    · rw [mem_range]
      by_contra hge
      push Not at hge
      rcases Nat.eq_zero_or_pos q with hq0 | hq0
      · subst hq0; simp at h2; omega
      · refine Nat.find_min this (m:=q-1) (by omega) ?_
        rwa [Nat.sub_add_cancel hq0]
    · simp only [ranksIn,mem_filter,mem_univ,true_and]
      refine ⟨?_,by rw [← mul_assoc,← pow_succ']; exact hf⟩
      rcases Nat.eq_zero_or_pos (Nat.find this) with h0 | h0
      · rw [h0]; simpa using h1
      · have := Nat.find_min this (m:=Nat.find this-1) (by omega)
        rw [Nat.sub_add_cancel h0] at this
        exact not_lt.mp this
  have hsum : ∑ j ∈ range q, tailCost j * √m ≤ tailTotal * √(m:ℝ) := by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (tailCost_summable.sum_le_tsum _ fun j _ => tailCost_nonneg j) hs.le
  have htail := Covered.uniform_tail (T:=T) (limit:=limit) hm0 (hl _) (k:=2^q*h)
    (by positivity) (I:=ranksIn m (2^q*h) m) fun r hr => (mem_filter.mp hr).2.1
  have hhead := head_cover (T:=T) (limit:=limit) hm0 (hl _) j₀ (fun _ => hl _) h
  have hall := (hhead.add (hmid.mono hsum subset_rfl) subset_rfl).add htail (U:=univ) fun r _ => by
    simp only [ranksIn,mem_union,mem_filter,mem_univ,true_and]
    have := r.isLt
    omega
  refine (csInf_le (early_below T m limit) (hall.factor hm0)).trans ?_
  have : (m:ℝ)/((2^q*h:ℕ):ℝ) ≤ √m := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nth_rewrite 1 [← hss]
    exact mul_le_mul_of_nonneg_left hq hs.le
  linarith

#print axioms JointRanks.Reading.harmonic_upper
#print axioms JointRanks.Reading.sample_upper
end JointRanks.Reading
