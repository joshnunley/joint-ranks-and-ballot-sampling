import FillLaw

/-! Weights of a history of reads. A weight that is steady on every draw, times
a potential in the names seen, cannot increase along a read. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L h T : ℕ}

open Classical in
/-- Weight of the entries of one row when the names below the first h come from
an independent order of the whole pool. -/
def flatRow (h : ℕ) (w : Finset (Fin L) → ℝ) (E : Entries (Fin L)) : ℝ :=
  if Consistent (cut h E) ∧ Consistent (deep h E) then
    w (names (cut h E)) / falling L (deep h E).card else 0

theorem flatRow_nonneg {w : Finset (Fin L) → ℝ} (hw : ∀ N, 0 ≤ w N) (E : Entries (Fin L)) :
    0 ≤ flatRow h w E := by
  unfold flatRow
  split
  · exact div_nonneg (hw _) (falling_nonneg _ _)
  · exact le_rfl

theorem flatRow_empty (w : Finset (Fin L) → ℝ) : flatRow h w ∅ = w ∅ := by
  have h2 : Consistent (∅ : Entries (Fin L)) := ⟨by simp,by simp⟩
  unfold flatRow
  rw [show cut h (∅ : Entries (Fin L)) = ∅ from rfl,show deep h (∅ : Entries (Fin L)) = ∅ from rfl,
    if_pos ⟨h2,h2⟩]
  simp [names,falling]

def flatWeight (h : ℕ) (w : Fin T → Finset (Fin L) → ℝ) (S : History T L) : ℝ :=
  ∏ j, flatRow h (w j) (S j)

theorem flatWeight_nonneg {w : Fin T → Finset (Fin L) → ℝ} (hw : ∀ j N, 0 ≤ w j N)
    (S : History T L) : 0 ≤ flatWeight h w S := prod_nonneg fun j _ => flatRow_nonneg (hw j) _

theorem flatWeight_empty (w : Fin T → Finset (Fin L) → ℝ) :
    flatWeight h w (fun _ => ∅ : History T L) = ∏ j, w j ∅ :=
  prod_congr rfl fun _ _ => flatRow_empty _

theorem flatWeight_zero (w : Fin T → Finset (Fin L) → ℝ) {S : History T L} {j : Fin T}
    (hj : ¬ (Consistent (cut h (S j)) ∧ Consistent (deep h (S j)))) : flatWeight h w S = 0 :=
  prod_eq_zero (mem_univ j) (if_neg hj)

theorem seen_top {S : History T L} {j : Fin T} {i c : Fin L} (hi : i.val < h) :
    seen h (grow S j i c) = Function.update (seen h S) j (insert c (seen h S j)) := by
  funext k
  unfold seen grow
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self,Function.update_self,cut_insert,if_pos hi,names_insert]
  · rw [Function.update_of_ne hk,Function.update_of_ne hk]

theorem seen_grow_deep {S : History T L} {j : Fin T} {i c : Fin L} (hi : ¬ i.val < h) :
    seen h (grow S j i c) = seen h S := by
  funext k
  unfold seen grow
  by_cases hk : k = j
  · subst hk
    rw [Function.update_self,cut_insert,if_neg hi]
  · rw [Function.update_of_ne hk]

theorem flat_step {w : Fin T → Finset (Fin L) → ℝ} (hw : ∀ j N, 0 ≤ w j N)
    {Ψ : (Fin T → Finset (Fin L)) → ℝ} (hΨ : ∀ N, 0 ≤ Ψ N) (S : History T L) (j : Fin T)
    (i : Fin L)
    (hstep : (∀ k, Consistent (cut h (S k)) ∧ Consistent (deep h (S k))) → i.val < h →
      i ∉ places (S j) →
      ∑ c ∈ univ \ seen h S j, w j (insert c (seen h S j)) *
          Ψ (Function.update (seen h S) j (insert c (seen h S j))) ≤
        w j (seen h S j) * Ψ (seen h S)) :
    ∑ c, flatWeight h w (grow S j i c) * Ψ (seen h (grow S j i c)) ≤
      flatWeight h w S * Ψ (seen h S) := by
  classical
  by_cases hS : ∀ k, Consistent (cut h (S k)) ∧ Consistent (deep h (S k))
  swap
  · push Not at hS
    obtain ⟨k,hk⟩ := hS
    have hk : ¬ (Consistent (cut h (S k)) ∧ Consistent (deep h (S k))) := fun e => hk e.1 e.2
    refine (sum_eq_zero fun c _ => ?_).trans_le
      (mul_nonneg (flatWeight_nonneg hw _) (hΨ _))
    rw [flatWeight_zero (j:=k) w fun e => hk ?_,zero_mul]
    have hsub : S k ⊆ grow S j i c k := by
      unfold grow
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; exact subset_insert _ _
      · rw [Function.update_of_ne hkj]
    exact ⟨e.1.subset (filter_subset_filter _ hsub),e.2.subset (filter_subset_filter _ hsub)⟩
  have hR : 0 ≤ ∏ k ∈ univ.erase j, flatRow h (w k) (S k) :=
    prod_nonneg fun k _ => flatRow_nonneg (hw k) _
  have e1 (c) : flatWeight h w (grow S j i c) =
      flatRow h (w j) (insert (i,c) (S j)) * ∏ k ∈ univ.erase j, flatRow h (w k) (S k) :=
    grow_prod (fun k => flatRow h (w k)) S j i c
  have e2 : flatWeight h w S = flatRow h (w j) (S j) * ∏ k ∈ univ.erase j, flatRow h (w k) (S k) :=
    (mul_prod_erase univ (fun k => flatRow h (w k) (S k)) (mem_univ j)).symm
  set R := ∏ k ∈ univ.erase j, flatRow h (w k) (S k)
  have e3 : flatRow h (w j) (S j) = w j (seen h S j) / falling L (deep h (S j)).card :=
    if_pos (hS j)
  by_cases hi : ∃ d, (i,d) ∈ S j
  · obtain ⟨d,hd⟩ := hi
    rw [sum_eq_single d]
    · have : grow S j i d = S := by
        unfold grow; rw [insert_eq_of_mem hd,Function.update_eq_self]
      rw [this]
    · intro c _ hcd
      rw [e1,show flatRow h (w j) (insert (i,c) (S j)) = 0 from if_neg fun hc => hcd ?_,zero_mul,
        zero_mul]
      by_cases hih : i.val < h
      · exact congrArg Prod.snd (hc.1.1 (mem_coe.mpr (mem_filter.mpr ⟨mem_insert_self (i,c) _,hih⟩))
          (mem_coe.mpr (mem_filter.mpr ⟨mem_insert_of_mem hd,hih⟩)) rfl)
      · exact congrArg Prod.snd (hc.2.1 (mem_coe.mpr (mem_filter.mpr ⟨mem_insert_self (i,c) _,hih⟩))
          (mem_coe.mpr (mem_filter.mpr ⟨mem_insert_of_mem hd,hih⟩)) rfl)
    · simp
  have hiE (c) : (i,c) ∉ S j := fun e => hi ⟨c,e⟩
  have hiP : i ∉ places (S j) := fun e => hi (mem_places.mp e)
  by_cases hih : i.val < h
  · have hs := hstep hS hih hiP
    have h1 (c) : flatRow h (w j) (insert (i,c) (S j)) ≤ if c ∈ univ \ seen h S j then
        w j (insert c (seen h S j)) / falling L (deep h (S j)).card else 0 := by
      unfold flatRow
      rw [cut_insert,deep_insert,if_pos hih,if_pos hih]
      split
      · rename_i hc
        have := (insert_consistent hc.1 fun e => hiE c (mem_filter.mp e).1).2
        rw [if_pos (show c ∈ univ \ seen h S j from mem_sdiff.mpr ⟨mem_univ _,this⟩),names_insert]
        exact le_rfl
      · split
        · exact div_nonneg (hw _ _) (falling_nonneg _ _)
        · exact le_rfl
    calc _ ≤ ∑ c, (if c ∈ univ \ seen h S j then w j (insert c (seen h S j)) *
          Ψ (Function.update (seen h S) j (insert c (seen h S j))) else 0) *
            (R / falling L (deep h (S j)).card) := by
          refine sum_le_sum fun c _ => ?_
          rw [e1,seen_top hih]
          refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 c) hR) (hΨ _)).trans_eq ?_
          split
          · ring
          · ring
      _ = (∑ c ∈ univ \ seen h S j, w j (insert c (seen h S j)) *
          Ψ (Function.update (seen h S) j (insert c (seen h S j)))) *
            (R / falling L (deep h (S j)).card) := by
          rw [← sum_mul,sum_ite_mem,univ_inter]
      _ ≤ (w j (seen h S j) * Ψ (seen h S)) * (R / falling L (deep h (S j)).card) :=
          mul_le_mul_of_nonneg_right hs (div_nonneg hR (falling_nonneg _ _))
      _ = _ := by rw [e2,e3]; ring
  · have h2 := step_fill univ (names (deep h (S j))) (hw j (seen h S j))
    simp only [subset_univ,if_true,card_univ,Fintype.card_fin,(hS j).2.names_card] at h2
    have h1 (c) : flatRow h (w j) (insert (i,c) (S j)) ≤ if c ∈ univ \ names (deep h (S j)) then
        w j (seen h S j) / falling L ((deep h (S j)).card+1) else 0 := by
      unfold flatRow
      rw [cut_insert,deep_insert,if_neg hih,if_neg hih]
      split
      · rename_i hc
        have h3 : (i,c) ∉ deep h (S j) := fun e => hiE c (mem_filter.mp e).1
        have := (insert_consistent hc.2 h3).2
        rw [if_pos (mem_sdiff.mpr ⟨mem_univ _,this⟩),card_insert_of_notMem h3]
        exact le_rfl
      · split
        · exact div_nonneg (hw _ _) (falling_nonneg _ _)
        · exact le_rfl
    simp only [e1,seen_grow_deep hih]
    rw [← sum_mul,← sum_mul,e2,e3]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hR) (hΨ _)
    refine (sum_le_sum fun c _ => h1 c).trans ?_
    rw [sum_ite_mem,univ_inter]
    exact h2

/-- Without a potential. -/
theorem flat_steady (hh : h ≤ L) {w : Fin T → Finset (Fin L) → ℝ} (hw : ∀ j, Steady h (w j))
    (S : History T L) (j : Fin T) (i : Fin L) :
    ∑ c, flatWeight h w (grow S j i c) ≤ flatWeight h w S := by
  have h1 := flat_step (Ψ:=fun _ => 1) (fun j => (hw j).nonneg) (fun _ => zero_le_one) S j i
    fun hc hi hiP => by
      simp only [mul_one]
      exact (hw j).step _ (cut_room hh (hc j).1 hi hiP)
  simpa only [mul_one] using h1

/-- The chance of a history is at most a constant times its flat weight. -/
theorem weight_flat (hh : h ≤ L) {N : ℕ} (hNL : h+N < L) (hb : (N:ℝ)*(h/((L:ℝ)-N)) < 1)
    {w : Fin T → Finset (Fin L) → ℝ} (hw : ∀ j, Steady h (w j)) {S : History T L}
    (hS : ∑ j, (S j).card ≤ N ∨ ¬ ∀ j, Consistent (S j)) :
    ∏ j, chance (fillLaw h (w j)) (S j) ≤ (1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹ * flatWeight h w S := by
  have hκ2 : 0 ≤ (1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹ := inv_nonneg.mpr (by linarith)
  by_cases hc : ∀ j, Consistent (S j)
  swap
  · push Not at hc
    obtain ⟨j,hj⟩ := hc
    rw [prod_eq_zero (mem_univ j) (chance_inconsistent _ hj)]
    exact mul_nonneg hκ2 (flatWeight_nonneg (fun j => (hw j).nonneg) S)
  have hS := hS.resolve_right (not_not.mpr hc)
  let s (j : Fin T) : ℕ := (deep h (S j)).card
  have hds : ∑ j, s j ≤ N := (sum_le_sum fun j _ => card_filter_le _ _).trans hS
  have h3 := falling_rows hNL hb s hds
  have h4 : flatWeight h w S = (∏ j, w j (seen h S j)) * ∏ j, 1/falling L (s j) := by
    unfold flatWeight
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    unfold flatRow
    rw [if_pos ⟨(hc j).subset (filter_subset _ _),(hc j).subset (filter_subset _ _)⟩,mul_one_div]
    rfl
  have h5 : ∏ j, chance (fillLaw h (w j)) (S j) ≤
      (∏ j, w j (seen h S j)) * ∏ j, 1/falling (L-h) (s j) := by
    rw [← prod_mul_distrib]
    refine prod_le_prod (fun j _ => chance_nonneg (fillLaw_nonneg hh (hw j).nonneg) _) fun j _ => ?_
    rw [mul_one_div]
    exact fill_bound hh (hw j) _ (S j) (hc j) rfl
  rw [h4]
  calc _ ≤ _ := h5
    _ ≤ (∏ j, w j (seen h S j)) * ((1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹ * ∏ j, 1/falling L (s j)) :=
      mul_le_mul_of_nonneg_left h3 (prod_nonneg fun j _ => (hw j).nonneg _)
    _ = _ := by ring

#print axioms JointRanks.Rare.flat_step
#print axioms JointRanks.Rare.weight_flat
end JointRanks.Rare
