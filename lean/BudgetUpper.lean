import DeepCover
import BudgetLower
import ScarceLower
import SampleLimits

/-! Upper bounds for a limit on the total number of reads. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare
variable {m N : ℕ}

theorem altogether_one (hN : 0 < N) (j₀ : Fin N) (r : Fin m) :
    altogether N fun i => if i = j₀ then {r} else ∅ := by
  unfold altogether
  rw [sum_eq_single j₀ (fun j _ h => by simp [h]) (by simp)]
  simpa using Nat.succ_le_of_lt hN

theorem altogether_allows {j₀ : Fin N} {J : Finset (Fin N)} (hj : j₀ ∉ J) {u : ℕ}
    (h : (J.card+1)*u ≤ N) (I : Finset (Fin m)) : allows (altogether N) I u j₀ J := by
  classical
  intro S hS
  unfold altogether
  calc ∑ j, (if j = j₀ ∨ j ∈ J then S j else ∅).card ≤ ∑ j, if j ∈ insert j₀ J then u else 0 := by
        refine sum_le_sum fun j _ => ?_
        by_cases hj : j = j₀ ∨ j ∈ J
        · rw [if_pos hj,if_pos (mem_insert.mpr hj)]; exact (hS j).2.le
        · rw [if_neg hj]; simp
    _ = (insert j₀ J).card*u := by rw [sum_ite_mem,univ_inter,sum_const,smul_eq_mul]
    _ = (J.card+1)*u := by rw [card_insert_of_notMem hj]
    _ ≤ N := h

theorem tailTotal_nonneg : 0 ≤ tailTotal := tsum_nonneg tailCost_nonneg

theorem tail_sum (q : ℕ) : ∑ j ∈ range q, tailCost j ≤ tailTotal :=
  tailCost_summable.sum_le_tsum _ fun j _ => tailCost_nonneg j

theorem budget_block (hm : 4 ≤ m) (hN : (N:ℝ) ≤ √m) {k j : ℕ} (hk0 : 0 < k) (hk : 8*k ≤ N)
    (hj : √(m:ℝ)/N ≤ k*(1/2)^j) :
    Covered N m (altogether N) (2*tailCost j*√m) (ranksIn m k (2*k)) := by
  classical
  have hm0 : 0 < m := by omega
  have hN0 : 0 < N := by omega
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hs2 : 2 ≤ √(m:ℝ) := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by exact_mod_cast hm)
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk0
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN0
  have hkN : 8*(k:ℝ) ≤ N := by exact_mod_cast hk
  have hle : 2*k ≤ m := by
    have : 2*(k:ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  let j₀ : Fin N := ⟨0,hN0⟩
  set t := N/(4*k)
  have ht0 : 0 < t := Nat.div_pos (by omega) (by omega)
  have ht1 : t*(4*k) ≤ N := Nat.div_mul_le_self _ _
  have ht2 : N < (t+1)*(4*k) := by
    have := Nat.lt_div_mul_add (a:=N) (b:=4*k) (by omega)
    rw [add_mul,one_mul]; exact this
  have ht3 : (N:ℝ) ≤ 8*(t*k) := by
    have h1 : (N:ℝ) ≤ (t+1)*(4*k) := by exact_mod_cast ht2.le
    have h2 : (1:ℝ) ≤ t := by exact_mod_cast ht0
    nlinarith
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht0
  have ht4 : t+1 ≤ N := by nlinarith
  obtain ⟨J,hJ1,hJ2⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin N)).erase j₀) (n:=t)
    (by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]; omega)
  have hj0 : j₀ ∉ J := fun h => (mem_erase.mp (hJ1 h)).1 rfl
  have hj1 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  have hc := one_block (T:=N) (limit:=altogether N) hm0 (by simp [altogether]) (I:=ranksIn m k (2*k))
    (k:=k) (u:=k) (fun r hr => (mem_filter.mp hr).2.1) (by rw [ranksIn_card hle]; omega) hk0 le_rfl
    (j₀:=j₀) (altogether_one hN0 j₀) hj0 (by rw [hJ2]; exact ht0)
    (altogether_allows hj0 (by rw [hJ2]; nlinarith) _)
    (δ:=1/((j:ℝ)+1)^2) (by positivity) (by rw [div_le_one (by positivity)]; nlinarith)
    (by
      rw [hJ2,mul_assoc]
      refine (mul_le_of_le_one_left (by positivity) ?_).trans ?_
      · rw [div_le_one (by positivity)]; nlinarith
      · have : (t:ℝ)*(4*k) ≤ N := by exact_mod_cast ht1
        nlinarith)
  refine hc.mono ?_ subset_rfl
  rw [hJ2]
  have h3 : √(m:ℝ)/(t*k^2) ≤ 8*(1/2)^j := by
    rw [div_le_iff₀ hN'] at hj
    rw [div_le_iff₀ (by positivity)]
    calc √(m:ℝ) ≤ k*(1/2)^j*N := hj
      _ ≤ k*(1/2)^j*(8*(t*k)) := by gcongr
      _ = _ := by ring
  calc 2*(1/((j:ℝ)+1)^2)*√m + 20*m/((1/((j:ℝ)+1)^2)^4*t*k^2) =
        (2/((j:ℝ)+1)^2 + 20*((j:ℝ)+1)^8*(√m/(t*k^2)))*√m := by
          nth_rewrite 2 [← hss]
          field_simp
    _ ≤ (2/((j:ℝ)+1)^2 + 20*((j:ℝ)+1)^8*(8*(1/2)^j))*√m := by gcongr
    _ ≤ (4/((j:ℝ)+1)^2 + 20*((j:ℝ)+1)^8*(8*(1/2)^j))*√m := by
        have : 2/((j:ℝ)+1)^2 ≤ 4/((j:ℝ)+1)^2 := by gcongr; norm_num
        gcongr
    _ = _ := by unfold tailCost; ring

theorem budget_upper (hm : 4 ≤ m) (hN8 : 8 ≤ N) (hN : (N:ℝ) ≤ √m) {h : ℕ} (hh : 0 < h)
    (hR : √(m:ℝ)/N ≤ h) {s a : ℕ} (hs4 : (4:ℝ) ≤ 2^s) (ha0 : 0 < a)
    (ha : 8*(√(m:ℝ)/N) ≤ 2^a) {E : ℝ} (hE : 0 < E) (hcap : (N:ℝ)*E ≤ a*m)
    (hdeep : 16*(a:ℝ)^2*m ≤ 2^s*E^2) :
    earlyRead m N ≤ √((m:ℝ)*H h) + (2*tailTotal+1)*√m + √((m:ℝ)*s) +
      (3*E + 64*(a:ℝ)^2*m^2/((N:ℝ)^2*E^2)) := by
  classical
  have hm0 : 0 < m := by omega
  have hN0 : 0 < N := by omega
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm0
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN0
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have hl0 : altogether (T:=N) (m:=m) N fun _ => ∅ := by simp [altogether]
  let j₀ : Fin N := ⟨0,hN0⟩
  obtain ⟨q,hq,hq'⟩ := exists_doublings hh ((N:ℝ)/8)
  have hmid := doubling_cover (T:=N) (m:=m) (limit:=altogether N) (h:=h) (q:=q)
    (M:=fun j => 2*tailCost j*√m) fun j hj => by
      refine budget_block hm hN (by positivity) ?_ ?_
      · have := hq' j hj
        have : 8*((2^j*h:ℕ):ℝ) ≤ N := by push_cast; linarith
        exact_mod_cast this
      · push_cast
        have : (2:ℝ)^j*(1/2)^j = 1 := by rw [← mul_pow]; norm_num
        calc √(m:ℝ)/N ≤ h := hR
          _ = 2^j*h*(1/2)^j := by rw [mul_right_comm,this,one_mul]
  set k₀ := 2^q*h
  have hk₀ : 0 < k₀ := by positivity
  have hk₀' : (N:ℝ)/8 ≤ k₀ := by unfold k₀; push_cast; exact hq
  have hint := interval_cover (T:=N) (limit:=altogether N) hm0 hl0 j₀ (altogether_one hN0 j₀)
    k₀ (2^s*k₀)
  set h' := 2^s*k₀
  have hh1 : 0 < h' := by positivity
  have hh2 : (2:ℝ)^s*(N/8) ≤ h' := by unfold h'; push_cast; gcongr
  obtain ⟨q',hq1,hq2⟩ := exists_doublings hh1 √(m:ℝ)
  have hqa : q' ≤ a := by
    by_contra hlt
    push Not at hlt
    have h1 := hq2 a hlt
    have h2 : √(m:ℝ) ≤ 2^a*(N/8) := by
      have := mul_le_mul_of_nonneg_right ha hN'.le
      rw [mul_assoc,div_mul_cancel₀ _ hN'.ne'] at this
      linarith
    have h3 : (N:ℝ)/8 ≤ h' := by
      refine le_trans ?_ hh2
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have h4 : (2:ℝ)^a*(N/8) ≤ 2^a*h' := by gcongr
    linarith
  set u := N/2
  have hu0 : 0 < u := by omega
  have hu1 : (u:ℝ) ≤ N/2 := Nat.cast_div_le
  have hu2 : (N:ℝ)/4 ≤ u := by
    have : N ≤ 4*u := by omega
    have : (N:ℝ) ≤ 4*u := by exact_mod_cast this
    linarith
  let j₁ : Fin N := ⟨1,by omega⟩
  have hj1 : j₀ ∉ ({j₁} : Finset (Fin N)) := by
    rw [mem_singleton]; intro e; exact absurd (congrArg Fin.val e) (by simp [j₀,j₁])
  have ha' : (0:ℝ) < a := Nat.cast_pos.mpr ha0
  have hdp := deep_cover (T:=N) (limit:=altogether N) hm hl0 (h:=h') (q:=q')
    (fun j hj => (hq2 j hj).le) hu0
    (by
      have : (u:ℝ) ≤ h' := by
        refine hu1.trans (le_trans ?_ hh2)
        have := mul_le_mul_of_nonneg_right hs4 (show 0 ≤ (N:ℝ)/8 by positivity)
        linarith
      exact_mod_cast this)
    (altogether_one hN0 j₀) (J:={j₁}) hj1 (by simp)
    (altogether_allows hj1 (by rw [card_singleton]; omega)) (A:=a) (by exact_mod_cast hqa) hE
    (by
      rw [card_singleton,Nat.cast_one,one_mul]
      refine le_trans ?_ hcap
      gcongr
      exact Nat.div_le_self _ _)
    (by
      calc 4*(a:ℝ)^2*u*m ≤ 4*(a:ℝ)^2*(N/2)*m := by gcongr
        _ = 16*(a:ℝ)^2*m*(N/8) := by ring
        _ ≤ 2^s*E^2*(N/8) := by gcongr
        _ = 2^s*(N/8)*E^2 := by ring
        _ ≤ _ := by gcongr)
  have htail := Covered.uniform_tail (T:=N) (limit:=altogether N) hm0 hl0 (k:=2^q'*h')
    (by positivity) (I:=ranksIn m (2^q'*h') m) fun r hr => (mem_filter.mp hr).2.1
  have hhead := head_cover (T:=N) (limit:=altogether N) hm0 hl0 j₀ (altogether_one hN0 j₀) h
  have hall := ((((hhead.add hmid subset_rfl).add hint subset_rfl).add hdp subset_rfl).add
    htail (U:=univ)) fun r _ => by
      simp only [ranksIn,mem_union,mem_filter,mem_univ,true_and]
      have := r.isLt
      omega
  refine (csInf_le (early_below N m _) (hall.factor hm0)).trans ?_
  have c1 : ∑ j ∈ range q, 2*tailCost j*√(m:ℝ) ≤ 2*tailTotal*√m := by
    rw [← sum_mul,← mul_sum]
    have := tail_sum q
    gcongr
  have c2 : √((m:ℝ)*∑ i ∈ Ico k₀ h', 1/((i:ℝ)+1)) ≤ √((m:ℝ)*s) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (harmonic_doublings hk₀ s) hm'.le)
  have c3 : (m:ℝ)/((2^q'*h':ℕ):ℝ) ≤ √m := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nth_rewrite 1 [← hss]
    exact mul_le_mul_of_nonneg_left hq1 hs.le
  have c4 : 4*(a:ℝ)^2*m^2/((({j₁} : Finset (Fin N)).card:ℝ)*(u:ℝ)^2*E^2) ≤
      64*(a:ℝ)^2*m^2/((N:ℝ)^2*E^2) := by
    rw [card_singleton,Nat.cast_one,one_mul]
    calc _ ≤ 4*(a:ℝ)^2*m^2/(((N:ℝ)/4)^2*E^2) := by gcongr
      _ = _ := by field_simp; ring
  linarith

#print axioms JointRanks.Reading.budget_upper
end JointRanks.Reading
