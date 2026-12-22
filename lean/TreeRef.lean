import TreeFold

/-! The reference weight of a history. It is a supermartingale along every
reading procedure, and on fresh histories it dominates the true weight after
averaging over the hidden set. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p : ℝ}

theorem falling_succ {n s : ℕ} : falling n (s+1) = ((n-s:ℕ):ℝ) * falling n s := by
  unfold falling; rw [Nat.descFactorial_succ]; push_cast; rfl

theorem step_fill (Y N : Finset (Fin L)) {q : ℝ} (hq : 0 ≤ q) :
    ∑ c ∈ univ \ N, (if insert c N ⊆ Y then q/falling Y.card (N.card+1) else 0) ≤
      if N ⊆ Y then q/falling Y.card N.card else 0 := by
  by_cases hN : N ⊆ Y
  · rw [if_pos hN,← sum_filter]
    have h1 : (univ \ N).filter (fun c => insert c N ⊆ Y) = Y \ N := by
      ext c
      simp only [mem_filter,mem_sdiff,mem_univ,true_and,insert_subset_iff]
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,hN⟩⟩
    rw [h1,sum_const,card_sdiff_of_subset hN,nsmul_eq_mul,falling_succ]
    rcases Nat.eq_zero_or_pos (Y.card - N.card) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero,zero_mul]
      exact div_nonneg hq (falling_nonneg _ _)
    · have : ((Y.card-N.card:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
      rw [mul_div_assoc',mul_div_mul_left _ _ this]
  · rw [if_neg hN]
    refine le_of_eq (sum_eq_zero fun c _ => if_neg fun h => hN ((subset_insert _ _).trans h))

theorem plain_step (hp : 0 ≤ p) (hp1 : p ≤ 1) {A : Finset (Fin L)} (hA : A.card = K)
    (N : Finset (Fin L)) : ∑ c ∈ univ \ N, plainRow p K A (insert c N) ≤ plainRow p K A N := by
  have hc : (univ \ A).card = L - K := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hA]
  have hd (M : Finset (Fin L)) : Disjoint M A ↔ M ⊆ univ \ A := by rw [subset_sdiff]; simp
  have h1 := step_fill A N (show 0 ≤ 1-p by linarith)
  have h2 := step_fill (univ \ A) N hp
  rw [hA] at h1
  rw [hc] at h2
  unfold plainRow
  rw [sum_add_distrib]
  refine add_le_add ((le_of_eq (sum_congr rfl fun c hc => ?_)).trans h1)
    ((le_of_eq (sum_congr rfl fun c hc => ?_)).trans (h2.trans (le_of_eq ?_)))
  · rw [card_insert_of_notMem (mem_sdiff.mp hc).2]
  · rw [card_insert_of_notMem (mem_sdiff.mp hc).2,Fintype.card_fin]; simp only [hd]
  · rw [Fintype.card_fin]; simp only [hd]

open Classical in
/-- Reference chance of the entries of one row. The names below the first h come
from an independent order of the whole pool. -/
def refRow (p : ℝ) (K h : ℕ) (A : Finset (Fin L)) (E : Entries (Fin L)) : ℝ :=
  if Consistent (cut h E) ∧ Consistent (deep h E) then
    plainRow p K A (names (cut h E)) / falling L (deep h E).card else 0

theorem refRow_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin L)) (E : Entries (Fin L)) :
    0 ≤ refRow p K h A E := by
  unfold refRow
  split
  · exact div_nonneg (plainRow_nonneg hp hp1 _ _) (falling_nonneg _ _)
  · exact le_rfl

theorem insert_consistent {E : Entries (Fin L)} {i c : Fin L} (hE : Consistent (insert (i,c) E))
    (h : (i,c) ∉ E) : i ∉ places E ∧ c ∉ names E := by
  constructor
  · intro hi
    obtain ⟨d,hd⟩ := mem_places.mp hi
    have := hE.1 (mem_coe.mpr (mem_insert_self (i,c) E)) (mem_coe.mpr (mem_insert_of_mem hd)) rfl
    exact h (this ▸ hd)
  · intro hi
    obtain ⟨d,hd⟩ := mem_names.mp hi
    have := hE.2 (mem_coe.mpr (mem_insert_self (i,c) E)) (mem_coe.mpr (mem_insert_of_mem hd)) rfl
    exact h (this ▸ hd)

theorem cut_insert {E : Entries (Fin L)} {i c : Fin L} :
    cut h (insert (i,c) E) = if i.val < h then insert (i,c) (cut h E) else cut h E := by
  unfold cut; rw [filter_insert]

theorem deep_insert {E : Entries (Fin L)} {i c : Fin L} :
    deep h (insert (i,c) E) = if i.val < h then deep h E else insert (i,c) (deep h E) := by
  unfold deep; rw [filter_insert]
  by_cases hi : i.val < h <;> simp [hi]

theorem refRow_step (hp : 0 ≤ p) (hp1 : p ≤ 1) {A : Finset (Fin L)} (hA : A.card = K)
    (E : Entries (Fin L)) (i : Fin L) :
    ∑ c, refRow p K h A (insert (i,c) E) ≤ refRow p K h A E := by
  classical
  have hnn := refRow_nonneg (K:=K) (h:=h) hp hp1 A
  by_cases hE : Consistent (cut h E) ∧ Consistent (deep h E)
  swap
  · rw [show refRow p K h A E = 0 from if_neg hE]
    refine le_of_eq (sum_eq_zero fun c _ => if_neg fun hc => hE ⟨?_,?_⟩)
    · exact hc.1.subset (filter_subset_filter _ (subset_insert _ _))
    · exact hc.2.subset (filter_subset_filter _ (subset_insert _ _))
  by_cases hi : ∃ d, (i,d) ∈ E
  · obtain ⟨d,hd⟩ := hi
    rw [sum_eq_single d]
    · rw [insert_eq_of_mem hd]
    · intro c _ hcd
      refine if_neg fun hc => hcd ?_
      by_cases hih : i.val < h
      · have h1 := hc.1.1 (mem_coe.mpr (mem_filter.mpr ⟨mem_insert_self (i,c) E,hih⟩))
          (mem_coe.mpr (mem_filter.mpr ⟨mem_insert_of_mem hd,hih⟩)) rfl
        exact congrArg Prod.snd h1
      · have h1 := hc.2.1 (mem_coe.mpr (mem_filter.mpr ⟨mem_insert_self (i,c) E,hih⟩))
          (mem_coe.mpr (mem_filter.mpr ⟨mem_insert_of_mem hd,hih⟩)) rfl
        exact congrArg Prod.snd h1
    · simp
  · have hiE (c) : (i,c) ∉ E := fun h => hi ⟨c,h⟩
    rw [show refRow p K h A E = plainRow p K A (names (cut h E)) / falling L (deep h E).card
      from if_pos hE]
    by_cases hih : i.val < h
    · have h1 (c) : refRow p K h A (insert (i,c) E) ≤ if c ∈ univ \ names (cut h E) then
          plainRow p K A (insert c (names (cut h E))) / falling L (deep h E).card else 0 := by
        unfold refRow
        rw [cut_insert,deep_insert,if_pos hih,if_pos hih]
        split
        · rename_i hc
          have := (insert_consistent hc.1 fun h => hiE c (mem_filter.mp h).1).2
          rw [if_pos (mem_sdiff.mpr ⟨mem_univ _,this⟩)]
          simp [names]
        · split
          · exact div_nonneg (plainRow_nonneg hp hp1 _ _) (falling_nonneg _ _)
          · exact le_rfl
      refine (sum_le_sum fun c _ => h1 c).trans ?_
      rw [sum_ite_mem,univ_inter,← sum_div]
      exact div_le_div_of_nonneg_right (plain_step hp hp1 hA _) (falling_nonneg _ _)
    · have h2 := step_fill univ (names (deep h E))
        (plainRow_nonneg (K:=K) hp hp1 A (names (cut h E)))
      simp only [subset_univ,if_true,card_univ,Fintype.card_fin,hE.2.names_card] at h2
      have h1 (c) : refRow p K h A (insert (i,c) E) ≤ if c ∈ univ \ names (deep h E) then
          plainRow p K A (names (cut h E)) / falling L ((deep h E).card+1) else 0 := by
        unfold refRow
        rw [cut_insert,deep_insert,if_neg hih,if_neg hih]
        split
        · rename_i hc
          have h3 : (i,c) ∉ deep h E := fun h => hiE c (mem_filter.mp h).1
          have := (insert_consistent hc.2 h3).2
          rw [if_pos (mem_sdiff.mpr ⟨mem_univ _,this⟩),card_insert_of_notMem h3]
        · split
          · exact div_nonneg (plainRow_nonneg hp hp1 _ _) (falling_nonneg _ _)
          · exact le_rfl
      refine (sum_le_sum fun c _ => h1 c).trans ?_
      rw [sum_ite_mem,univ_inter]
      exact h2

def refWeight (p : ℝ) (K h : ℕ) (A : Finset (Fin L)) (S : History T L) : ℝ :=
  ∏ j, refRow p K h A (S j)

theorem refWeight_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin L)) (S : History T L) :
    0 ≤ refWeight p K h A S := prod_nonneg fun _ _ => refRow_nonneg hp hp1 _ _

/-- Products over the draws change in one factor along a read. -/
theorem grow_prod (f : Fin T → Entries (Fin L) → ℝ) (S : History T L) (j : Fin T) (i c : Fin L) :
    ∏ k, f k (grow S j i c k) = f j (insert (i,c) (S j)) * ∏ k ∈ univ.erase j, f k (S k) := by
  rw [← mul_prod_erase _ _ (mem_univ j)]
  congr 1
  · rw [grow,Function.update_self]
  · refine prod_congr rfl fun k hk => ?_
    rw [grow,Function.update_of_ne (mem_erase.mp hk).1]

theorem refWeight_step (hp : 0 ≤ p) (hp1 : p ≤ 1) {A : Finset (Fin L)} (hA : A.card = K)
    (S : History T L) (j : Fin T) (i : Fin L) :
    ∑ c, refWeight p K h A (grow S j i c) ≤ refWeight p K h A S := by
  unfold refWeight
  simp only [grow_prod fun _ => refRow p K h A]
  rw [← sum_mul,← mul_prod_erase univ (fun j => refRow p K h A (S j)) (mem_univ j)]
  exact mul_le_mul_of_nonneg_right (refRow_step hp hp1 hA _ _)
    (prod_nonneg fun _ _ => refRow_nonneg hp hp1 _ _)

theorem refWeight_empty (_hp : p ≤ 1) (_hp0 : 0 ≤ p) (A : Finset (Fin L)) :
    refWeight p K h A (fun _ => ∅ : History T L) = 1 := by
  have h1 : refRow p K h A (∅ : Entries (Fin L)) = 1 := by
    have h2 : Consistent (∅ : Entries (Fin L)) := ⟨by simp,by simp⟩
    unfold refRow
    rw [show cut h (∅ : Entries (Fin L)) = ∅ from rfl,show deep h (∅ : Entries (Fin L)) = ∅ from rfl,
      if_pos ⟨h2,h2⟩]
    simp [names,plainRow,falling]
  unfold refWeight
  rw [prod_congr rfl fun _ _ => h1,prod_const_one]

theorem falling_ratio {N s : ℕ} (hL : h+N < L) (hs : s ≤ N) :
    falling L s * (1-(h:ℝ)/((L:ℝ)-N))^s ≤ falling (L-h) s := by
  have hN : (0:ℝ) < (L:ℝ)-N := by
    have : (N:ℝ)+1 ≤ L := by exact_mod_cast (by omega : N+1 ≤ L)
    linarith
  have hh : (h:ℝ) ≤ (L:ℝ)-N := by
    have : (h:ℝ)+N ≤ L := by exact_mod_cast hL.le
    linarith
  have hx : 0 ≤ 1-(h:ℝ)/((L:ℝ)-N) := by rw [sub_nonneg,div_le_one hN]; exact hh
  induction s with
  | zero => simp [falling]
  | succ s ih =>
    rw [falling_succ,falling_succ,pow_succ]
    have h1 : ((L-s:ℕ):ℝ)*(1-(h:ℝ)/((L:ℝ)-N)) ≤ ((L-h-s:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      have h2 : (L:ℝ)-N ≤ (L:ℝ)-s := by
        have : (s:ℝ) ≤ N := by exact_mod_cast (by omega : s ≤ N)
        linarith
      have h3 : (h:ℝ) ≤ ((L:ℝ)-s)*(h/((L:ℝ)-N)) := by
        rw [mul_div_assoc',le_div_iff₀ hN]
        nlinarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
      linarith
    calc _ = (((L-s:ℕ):ℝ)*(1-(h:ℝ)/((L:ℝ)-N)))*(falling L s*(1-(h:ℝ)/((L:ℝ)-N))^s) := by ring
      _ ≤ _ := mul_le_mul h1 (ih (by omega)) (mul_nonneg (falling_nonneg _ _) (pow_nonneg hx _))
          (Nat.cast_nonneg _)

theorem falling_rows {N : ℕ} (hL : h+N < L) (hb : (N:ℝ)*(h/((L:ℝ)-N)) < 1) (s : Fin T → ℕ)
    (hs : ∑ j, s j ≤ N) :
    ∏ j, 1/falling (L-h) (s j) ≤ (1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹ * ∏ j, 1/falling L (s j) := by
  set x := (h:ℝ)/((L:ℝ)-N)
  have hN : (0:ℝ) < (L:ℝ)-N := by
    have : (N:ℝ)+1 ≤ L := by exact_mod_cast (by omega : N+1 ≤ L)
    linarith
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hx1 : x < 1 := by
    unfold x
    rw [div_lt_one hN]
    have : (h:ℝ)+N < L := by exact_mod_cast hL
    linarith
  have hy : 0 < 1-x := by linarith
  have hsj (j) : s j ≤ N := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hs
  have hf (j) : 0 < falling L (s j) := falling_pos (by have := hsj j; omega)
  have h1 : ∏ j, 1/falling (L-h) (s j) ≤ ∏ j, (1/falling L (s j) * ((1-x)^(s j))⁻¹) := by
    refine prod_le_prod (fun j _ => div_nonneg zero_le_one (falling_nonneg _ _)) fun j _ => ?_
    rw [one_div,one_div,← mul_inv]
    exact inv_anti₀ (mul_pos (hf j) (pow_pos hy _)) (falling_ratio hL (hsj j))
  refine h1.trans ?_
  rw [prod_mul_distrib,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ =>
    div_nonneg zero_le_one (falling_nonneg _ _))
  rw [prod_inv_distrib,prod_pow_eq_pow_sum]
  refine inv_anti₀ (by linarith) ?_
  calc 1-(N:ℝ)*x = 1+(N:ℝ)*(-x) := by ring
    _ ≤ (1+(-x))^N := one_add_mul_le_pow (by linarith) N
    _ = (1-x)^N := by ring
    _ ≤ _ := pow_le_pow_of_le_one hy.le (by linarith) hs

#print axioms JointRanks.Rare.refWeight_step
#print axioms JointRanks.Rare.falling_rows
end JointRanks.Rare
