import DiluteStale

/-! Two companions of the distinguished name rarely occur on other lists. The
potential multiplies by z for every background name that the marked list shares
with another list. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p ρ : ℝ} {limit : Asked T (L+o) → Prop} {d : ℕ}

/-- List j is marked and the others follow the common law. -/
def markedW (p ρ : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (j i : Fin T) :
    Finset (Fin L) → ℝ :=
  if i = j then markW h (univ \ A) a else veilW p ρ h A a

/-- Potential of the names shared with list j. -/
def shareΨ (A : Finset (Fin L)) (z η₁ η₂ : ℝ) (j : Fin T) (N : Fin T → Finset (Fin L)) : ℝ :=
  z^(matched A j N).card / ((1+η₁)^(N j).card * (1+η₂)^(∑ i ∈ univ.erase j, (N i).card))

theorem markedW_nonneg (hs : Dilute L K h p ρ) {A : Finset (Fin L)} {a : Fin L} (ha : a ∈ A)
    (j i : Fin T) (N : Finset (Fin L)) : 0 ≤ markedW p ρ h A a j i N := by
  unfold markedW
  split
  · exact markW_nonneg _ _ _ _
  · exact (veil_steady hs ha).nonneg N

theorem share_step (hs : Dilute L K h p ρ) {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L}
    (ha : a ∈ A) (hdL : d < L-K) {z : ℝ} (hz : 1 ≤ z) (j i : Fin T) (N : Fin T → Finset (Fin L))
    (hN : ∀ k, (N k).card ≤ d) (hh : (N i).card < h) :
    ∑ c ∈ univ \ N i, markedW p ρ h A a j i (insert c (N i)) *
        shareΨ A z (z*(T*d:ℕ)*(1/(((L-K:ℕ):ℝ)-d))) (z*d*(1/(((L-K:ℕ):ℝ)-d))) j
          (Function.update N i (insert c (N i))) ≤
      markedW p ρ h A a j i (N i) *
        shareΨ A z (z*(T*d:ℕ)*(1/(((L-K:ℕ):ℝ)-d))) (z*d*(1/(((L-K:ℕ):ℝ)-d))) j N := by
  set lam := 1/(((L-K:ℕ):ℝ)-d)
  have hl : 0 < lam := by
    have : (d:ℝ) < ((L-K:ℕ):ℝ) := by exact_mod_cast hdL
    exact one_div_pos.mpr (by linarith)
  have hz0 : 0 < z := by linarith
  set η₁ := z*(T*d:ℕ)*lam
  set η₂ := z*d*lam
  have h1 : 0 < 1+η₁ := by positivity
  have h2 : 0 < 1+η₂ := by positivity
  have hw := markedW_nonneg hs ha j i
  have hnot : a ∉ univ \ A := fun e => (mem_sdiff.mp e).2 ha
  have hpow {m m' : ℕ} {P : Prop} [Decidable P] (hm : m' ≤ m + if P then 1 else 0) :
      z^m' ≤ z^m * if P then 1+z else 1 := by
    split at hm
    · calc z^m' ≤ z^(m+1) := pow_le_pow_right₀ hz hm
        _ = z^m*z := pow_succ _ _
        _ ≤ _ := by rename_i hP; rw [if_pos hP]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · rename_i hP
      rw [if_neg hP,mul_one]; exact pow_le_pow_right₀ hz hm
  by_cases hij : i = j
  · subst hij
    let B := (univ.erase i).biUnion N \ A
    have hB : (B.card:ℝ) ≤ (T*d:ℕ) := by
      have : B.card ≤ T*d := by
        refine (card_le_card sdiff_subset).trans (card_biUnion_le.trans ?_)
        refine (sum_le_sum_of_subset (subset_univ _)).trans ((sum_le_sum fun k _ => hN k).trans_eq ?_)
        simp
      exact_mod_cast this
    have hsum (c) (hc : c ∉ N i) : ∑ k ∈ univ.erase i, (Function.update N i (insert c (N i)) k).card =
        ∑ k ∈ univ.erase i, (N k).card := sum_congr rfl fun k hk => by
      rw [Function.update_of_ne (mem_erase.mp hk).1]
    have h3 := surcharge (w:=markedW p ρ h A a i i) (N:=N i) (B:=B) (lam:=lam) (z:=z)
      (b:=(T*d:ℕ)) hw (by
        unfold markedW; rw [if_pos rfl]; exact mark_step hs.pos hnot hh) hz0.le hl.le
      (fun c hc hcN => by
        unfold markedW; rw [if_pos rfl]
        have := mark_single (h:=h) hnot (mem_sdiff.mpr ⟨mem_univ c,(mem_sdiff.mp hc).2⟩) hcN (hN i)
          (by rw [ground_card hA]; exact hdL)
        rwa [ground_card hA] at this) hB (φ:=fun c => if c ∈ B then 1+z else 1) fun c => le_rfl
    have hD : 0 < (1+η₁)^(N i).card * (1+η₂)^(∑ k ∈ univ.erase i, (N k).card) := by positivity
    calc _ ≤ ∑ c ∈ univ \ N i, (markedW p ρ h A a i i (insert c (N i)) * if c ∈ B then 1+z else 1) *
          (z^(matched A i N).card / ((1+η₁)^(N i).card * (1+η₂)^(∑ k ∈ univ.erase i, (N k).card)) /
            (1+η₁)) := by
          refine sum_le_sum fun c hc => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hw _)
          have hcN := (mem_sdiff.mp hc).2
          unfold shareΨ
          rw [hsum c hcN,Function.update_self,card_insert_of_notMem hcN,pow_succ]
          have h4 := hpow (matched_self A i N c)
          calc _ ≤ (z^(matched A i N).card * if c ∈ B then 1+z else 1) /
                ((1+η₁)^(N i).card * (1+η₁) * (1+η₂)^(∑ k ∈ univ.erase i, (N k).card)) :=
                div_le_div_of_nonneg_right h4 (by positivity)
            _ = _ := by field_simp
      _ = (∑ c ∈ univ \ N i, markedW p ρ h A a i i (insert c (N i)) * if c ∈ B then 1+z else 1) *
          (z^(matched A i N).card / ((1+η₁)^(N i).card * (1+η₂)^(∑ k ∈ univ.erase i, (N k).card)) /
            (1+η₁)) := (sum_mul _ _ _).symm
      _ ≤ ((1+η₁) * markedW p ρ h A a i i (N i)) *
          (z^(matched A i N).card / ((1+η₁)^(N i).card * (1+η₂)^(∑ k ∈ univ.erase i, (N k).card)) /
            (1+η₁)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by unfold shareΨ; field_simp
  · let B := N j \ A
    have hB : (B.card:ℝ) ≤ d := by exact_mod_cast (card_le_card sdiff_subset).trans (hN j)
    have hsum (c) (hc : c ∉ N i) : ∑ k ∈ univ.erase j, (Function.update N i (insert c (N i)) k).card =
        ∑ k ∈ univ.erase j, (N k).card + 1 := by
      have hi : i ∈ univ.erase j := mem_erase.mpr ⟨hij,mem_univ _⟩
      rw [← add_sum_erase _ _ hi,← add_sum_erase _ (fun k => (N k).card) hi,Function.update_self,
        card_insert_of_notMem hc]
      have : ∑ k ∈ (univ.erase j).erase i, (Function.update N i (insert c (N i)) k).card =
          ∑ k ∈ (univ.erase j).erase i, (N k).card := sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (mem_erase.mp hk).1]
      rw [this]; ring
    have h3 := surcharge (w:=markedW p ρ h A a j i) (N:=N i) (B:=B) (lam:=lam) (z:=z)
      (b:=d) hw (by
        unfold markedW; rw [if_neg hij]; exact (veil_steady hs ha).step _ hh) hz0.le hl.le
      (fun c hc hcN => by
        unfold markedW; rw [if_neg hij]
        exact veil_single hs hA ha (mem_sdiff.mp hc).2 hcN (hN i) hdL)
      hB (φ:=fun c => if c ∈ B then 1+z else 1) fun c => le_rfl
    have hD : 0 < (1+η₁)^(N j).card * (1+η₂)^(∑ k ∈ univ.erase j, (N k).card) := by positivity
    calc _ ≤ ∑ c ∈ univ \ N i, (markedW p ρ h A a j i (insert c (N i)) * if c ∈ B then 1+z else 1) *
          (z^(matched A j N).card / ((1+η₁)^(N j).card * (1+η₂)^(∑ k ∈ univ.erase j, (N k).card)) /
            (1+η₂)) := by
          refine sum_le_sum fun c hc => ?_
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (hw _)
          have hcN := (mem_sdiff.mp hc).2
          unfold shareΨ
          rw [hsum c hcN,Function.update_of_ne (Ne.symm hij),pow_succ (1+η₂)]
          have h4 := hpow (matched_other A hij N c)
          calc _ ≤ (z^(matched A j N).card * if c ∈ B then 1+z else 1) /
                ((1+η₁)^(N j).card * ((1+η₂)^(∑ k ∈ univ.erase j, (N k).card) * (1+η₂))) :=
                div_le_div_of_nonneg_right h4 (by positivity)
            _ = _ := by field_simp
      _ = (∑ c ∈ univ \ N i, markedW p ρ h A a j i (insert c (N i)) * if c ∈ B then 1+z else 1) *
          (z^(matched A j N).card / ((1+η₁)^(N j).card * (1+η₂)^(∑ k ∈ univ.erase j, (N k).card)) /
            (1+η₂)) := (sum_mul _ _ _).symm
      _ ≤ ((1+η₂) * markedW p ρ h A a j i (N i)) *
          (z^(matched A j N).card / ((1+η₁)^(N j).card * (1+η₂)^(∑ k ∈ univ.erase j, (N k).card)) /
            (1+η₂)) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by unfold shareΨ; field_simp

/-- A shared name that is a companion of a on a marked list is in the background. -/
theorem repeats_matched {A : Finset (Fin L)} {a : Fin L} {j : Fin T} {N : Fin T → Finset (Fin L)}
    (haN : a ∈ N j) (hm : markW h (univ \ A) a (N j) ≠ 0) : repeats N a j ⊆ matched A j N := by
  have h1 : (N j).erase a ⊆ univ \ A := by
    by_contra e
    apply hm
    unfold markW
    rw [if_pos haN,backW_eq,if_neg e,mul_zero]
  intro c hc
  obtain ⟨hcN,hca,i,hi,hci⟩ := mem_filter.mp hc
  have h2 := (mem_sdiff.mp (h1 (mem_erase.mpr ⟨hca,hcN⟩))).2
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hcN,h2⟩,
    mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩,hci⟩⟩

open Classical in
/-- Some list with a has two companions that occur elsewhere. -/
def Twice (a : Fin L) (j : Fin T) (N : Fin T → Finset (Fin L)) : Prop :=
  a ∈ N j ∧ 2 ≤ (repeats N a j).card

theorem veilFlat_marked {A : Finset (Fin L)} {a : Fin L} (ha : a ∈ A) (S : History T L) (j : Fin T)
    (haN : a ∈ seen h S j) :
    veilFlat p ρ h A a S = p * flatWeight h (markedW p ρ h A a j) S := by
  unfold veilFlat flatWeight
  rw [← mul_prod_erase univ _ (mem_univ j),
    ← mul_prod_erase univ (fun i => flatRow h (markedW p ρ h A a j i) (S i)) (mem_univ j),← mul_assoc]
  congr 1
  · unfold flatRow markedW
    rw [if_pos rfl]
    split
    · have : veilW p ρ h A a (names (cut h (S j))) =
          p * markW h (univ \ A) a (names (cut h (S j))) := by
        unfold veilW; rw [pair_a ha (show a ∈ names (cut h (S j)) from haN)]; ring
      change veilW p ρ h A a (names (cut h (S j))) / _ = _
      rw [this]; ring
    · ring
  · refine prod_congr rfl fun i hi => ?_
    unfold markedW
    rw [if_neg (mem_erase.mp hi).1]

open Classical in
theorem twice_shared (hs : Dilute L K h p ρ) (hclosed : Closed limit)
    (hd : ∀ R, limit R → ∀ j, (R j).card ≤ d) (hdL : d < L-K) {A : Finset (Fin L)}
    (hA : A.card = K) {a : Fin L} (ha : a ∈ A) {z : ℝ} (hz : 1 ≤ z) (j : Fin T)
    (t : Tree T (L+o)) (ht : t.legal limit fun _ => ∅) :
    fold hs.le (fun S _ => veilFlat p ρ h A a S * if Twice a j (seen h S) then 1 else 0) t
      (fun _ => ∅) ≤
      p * (1/z^2 * ((1+z*(T*d:ℕ)*(1/(((L-K:ℕ):ℝ)-d)))^d *
        (1+z*d*(1/(((L-K:ℕ):ℝ)-d)))^(T*d))) := by
  have hz0 : 0 < z := by linarith
  have hp := hs.p0
  have hL : 0 < L := by have := hs.pos; have := hs.le; omega
  have hsub {R : Asked T (L+o)} {i : Fin T} {r : Fin (L+o)} (hR : limit (Function.update R i (insert r (R i))))
      (k) : (R k).card ≤ d := (card_le_card (update_grows R i r k)).trans (hd _ hR k)
  have hl : 0 < 1/(((L-K:ℕ):ℝ)-d) := by
    have : (d:ℝ) < ((L-K:ℕ):ℝ) := by exact_mod_cast hdL
    exact one_div_pos.mpr (by linarith)
  set lam := 1/(((L-K:ℕ):ℝ)-d) with hlam
  set η₁ := z*(T*d:ℕ)*lam with hη₁
  set η₂ := z*d*lam with hη₂
  have h1 : 0 < 1+η₁ := by positivity
  have h2 : 0 < 1+η₂ := by positivity
  have hΨ (N : Fin T → Finset (Fin L)) : 0 ≤ shareΨ A z η₁ η₂ j N := by unfold shareΨ; positivity
  have hw := fun i => markedW_nonneg (T:=T) hs ha j i
  let U (S : History T L) : ℝ := flatWeight h (markedW p ρ h A a j) S * shareΨ A z η₁ η₂ j (seen h S)
  have hU0 (S) : 0 ≤ U S := mul_nonneg (flatWeight_nonneg hw S) (hΨ _)
  have e1 : fold hs.le (fun S _ => veilFlat p ρ h A a S * if Twice a j (seen h S) then 1 else 0) t
      (fun _ => ∅) ≤
      fold hs.le (fun S _ => (p * (1/z^2 * ((1+η₁)^d * (1+η₂)^(T*d)))) * U S) t (fun _ => ∅) := by
    refine fold_mono (limit:=limit) (fun R S q hS hR _ => ?_) t _ _ ht (within_empty _)
    have hpos : 0 ≤ (p * (1/z^2 * ((1+η₁)^d * (1+η₂)^(T*d)))) * U S :=
      mul_nonneg (by positivity) (hU0 S)
    split
    swap
    · rw [mul_zero]; exact hpos
    rename_i htw
    rw [mul_one,veilFlat_marked ha S j htw.1]
    have hf := flatWeight_nonneg (h:=h) hw S
    by_cases h0 : flatWeight h (markedW p ρ h A a j) S = 0
    · rw [h0,mul_zero]; exact hpos
    have hcon (k) : Consistent (cut h (S k)) ∧ Consistent (deep h (S k)) := by
      by_contra e; exact h0 (flatWeight_zero _ e)
    have hm : markW h (univ \ A) a (seen h S j) ≠ 0 := fun e => h0 (prod_eq_zero (mem_univ j) (by
      unfold flatRow markedW
      rw [if_pos rfl,if_pos (hcon j)]
      change markW h (univ \ A) a (seen h S j) / _ = 0
      rw [e,zero_div]))
    have h3 : 2 ≤ (matched A j (seen h S)).card :=
      htw.2.trans (card_le_card (repeats_matched htw.1 hm))
    have hcard (k) : (seen h S k).card ≤ d := (seen_within hS k (hcon k).1).trans (hd R hR k)
    have h4 : ∑ i ∈ univ.erase j, (seen h S i).card ≤ T*d := by
      refine (sum_le_sum_of_subset (subset_univ _)).trans ((sum_le_sum fun k _ => hcard k).trans_eq ?_)
      simp
    have h5 : 1 ≤ 1/z^2 * ((1+η₁)^d * (1+η₂)^(T*d)) * shareΨ A z η₁ η₂ j (seen h S) := by
      unfold shareΨ
      have g1 : (1+η₁)^(seen h S j).card ≤ (1+η₁)^d :=
        pow_le_pow_right₀ (by linarith [show 0 ≤ η₁ by positivity]) (hcard j)
      have g2 : (1+η₂)^(∑ i ∈ univ.erase j, (seen h S i).card) ≤ (1+η₂)^(T*d) :=
        pow_le_pow_right₀ (by linarith [show 0 ≤ η₂ by positivity]) h4
      have g3 : z^2 ≤ z^(matched A j (seen h S)).card := pow_le_pow_right₀ hz h3
      rw [mul_div_assoc',one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_div,
        one_le_div (by positivity)]
      calc _ ≤ z^(matched A j (seen h S)).card * ((1+η₁)^d * (1+η₂)^(T*d)) := by gcongr
        _ = _ := by ring
    calc _ = p * flatWeight h (markedW p ρ h A a j) S * 1 := by ring
      _ ≤ p * flatWeight h (markedW p ρ h A a j) S *
          (1/z^2 * ((1+η₁)^d * (1+η₂)^(T*d)) * shareΨ A z η₁ η₂ j (seen h S)) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg hp hf)
      _ = _ := by ring
  refine e1.trans ?_
  rw [fold_mul]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine (fold_super (limit:=limit) (U:=U) hL hclosed (fun R S q _ _ _ => le_rfl)
    (fun R S i k hS hR => ?_) t _ _ ht (within_empty _)).trans_eq ?_
  · refine flat_step hw hΨ S i k fun hcon hk hkP => ?_
    refine share_step hs hA ha hdL hz j i (seen h S) (fun l => ?_) (cut_room hs.le (hcon i).1 hk hkP)
    exact (seen_within hS l (hcon l).1).trans (hsub hR l)
  · have e2 : ∀ i, markedW p ρ h A a j i ∅ = 1 := fun i => by
      unfold markedW; split
      · exact markW_empty hs.pos _ _
      · exact veil_empty hs A a
    unfold U
    rw [flatWeight_empty,prod_congr rfl fun i _ => e2 i]
    simp [shareΨ,matched,seen,cut,names]

#print axioms JointRanks.Rare.twice_shared
end JointRanks.Rare
