import ProbeCharge

/-! Total cost of the mean charges on one ballot, and the shortfall they cover. -/
noncomputable section
namespace JointRanks.Degree.Plan
open Finset Real JointRanks.Reading
variable {m : ℕ} [NeZero m] (D : Plan m) {v : ℕ} {S : Finset (Fin m)}

/-- Terminal value of the short list. -/
def deepL (ρ : ℝ) (v : ℕ) : ℝ := (1/(D.cut 0:ℝ) + ρ/(v:ℝ)^2*H (D.cut D.b))/4

theorem mean_bound {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ∀ i < D.b, (D.cut (i+1):ℝ) ≤ ρ*D.cut i) (hv : 0 < v)
    (B : Ballot m) :
    ∑ r : Fin m, ∑ i, (if r ∈ D.block i then (if B r ∈ S then 1/((r.val:ℝ)+1) *
      kernel v (count (member S B) r.val/(D.cut (i.val+1):ℝ)) else 0) else 0) ≤ 4*D.deepL ρ v := by
  have hv' : (0:ℝ) < v := Nat.cast_pos.mpr hv
  have h0 : (0:ℝ) < D.cut 0 := Nat.cast_pos.mpr (by have := D.deep; omega)
  let g (c : ℕ) : ℝ := if c = 0 then 1/(D.cut 0:ℝ) else ρ/((v:ℝ)^2*c)
  have g0 (c : ℕ) : 0 ≤ g c := by unfold g; split <;> positivity
  have h1 (r : Fin m) : ∑ i, (if r ∈ D.block i then (if B r ∈ S then 1/((r.val:ℝ)+1) *
      kernel v (count (member S B) r.val/(D.cut (i.val+1):ℝ)) else 0) else 0) ≤
      if r.val < D.cut D.b then (if member S B r.val then g (count (member S B) r.val) else 0) else 0 := by
    have em : member S B r.val ↔ B r ∈ S := by simp [member]
    have hM : 0 ≤ if r.val < D.cut D.b then
        (if member S B r.val then g (count (member S B) r.val) else 0) else 0 := by
      split
      · split; exacts [g0 _,le_rfl]
      · exact le_rfl
    refine D.block_sum r _ hM fun i hi => ?_
    have hb := D.mem_block.mp hi
    have hlt : r.val < D.cut D.b := hb.2.trans_le (D.cut_mono (Nat.succ_le_of_lt i.isLt) le_rfl)
    rw [if_pos hlt]
    by_cases hS : B r ∈ S
    · rw [if_pos hS,if_pos (em.mpr hS)]
      obtain ⟨x0,x1⟩ := D.share_bounds (S:=S) B hi
      obtain ⟨k0,k1,k2,_⟩ := kernel_bounds hv x0 x1.le
      set c := count (member S B) r.val
      have hr1 : (0:ℝ) < (r.val:ℝ)+1 := by positivity
      have hc : (0:ℝ) < D.cut i := Nat.cast_pos.mpr (D.cut_pos i)
      have hc' : (0:ℝ) < D.cut (i.val+1) := Nat.cast_pos.mpr (D.next_pos i)
      have hcr : (D.cut i:ℝ) ≤ (r.val:ℝ)+1 := by
        have : (D.cut i:ℝ) ≤ r.val := Nat.cast_le.mpr hb.1
        linarith
      unfold g
      split
      · have : (D.cut 0:ℝ) ≤ (r.val:ℝ)+1 :=
          le_trans (Nat.cast_le.mpr (D.cut_mono (Nat.zero_le _) i.isLt.le)) hcr
        calc _ ≤ 1/((r.val:ℝ)+1)*1 := mul_le_mul_of_nonneg_left k1 (by positivity)
          _ ≤ _ := by rw [mul_one]; exact one_div_le_one_div_of_le h0 this
      · rename_i hc0
        have hcp : (0:ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc0)
        have h2 : kernel v ((c:ℝ)/(D.cut (i.val+1):ℝ)) ≤ D.cut (i.val+1)/((v:ℝ)^2*c) := by
          rw [le_div_iff₀ (by positivity)]
          calc _ = kernel v ((c:ℝ)/(D.cut (i.val+1):ℝ))*(v:ℝ)^2*((c:ℝ)/(D.cut (i.val+1):ℝ))*
                D.cut (i.val+1) := by field_simp
            _ ≤ 1*D.cut (i.val+1) := mul_le_mul_of_nonneg_right k2 hc'.le
            _ = _ := one_mul _
        calc _ ≤ 1/((r.val:ℝ)+1)*(D.cut (i.val+1)/((v:ℝ)^2*c)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ 1/(D.cut i:ℝ)*(ρ*D.cut i/((v:ℝ)^2*c)) := by
              gcongr
              exact hr i i.isLt
          _ = _ := by field_simp
    · rw [if_neg hS]
      split; exacts [g0 _,le_rfl]
  refine (sum_le_sum fun r _ => h1 r).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < D.cut D.b then
    (if member S B j then g (count (member S B) j) else 0) else 0) m,← sum_filter]
  have h2 : (range m).filter (· < D.cut D.b) = range (D.cut D.b) := by
    ext j; simp only [mem_filter,mem_range]; have := D.last; omega
  rw [h2,count_sum]
  have h3 : ∑ c ∈ range (count (member S B) (D.cut D.b)), g c ≤ ∑ c ∈ range (D.cut D.b+1), g c :=
    sum_le_sum_of_subset_of_nonneg (range_mono ((count_le _ _).trans (Nat.le_succ _)))
      fun _ _ _ => g0 _
  refine h3.trans_eq ?_
  rw [sum_range_succ']
  have h4 (c : ℕ) : g (c+1) = ρ/(v:ℝ)^2*(1/((c:ℝ)+1)) := by
    unfold g
    rw [if_neg (Nat.succ_ne_zero c)]; push_cast; field_simp
  simp only [h4,← mul_sum]
  unfold deepL H g
  rw [if_pos rfl]; ring

omit [NeZero m] in
theorem deepL_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ D.deepL ρ v := by
  unfold deepL H; positivity

theorem price_bound {L : ℝ} {xs : List ℝ} (hx : ∀ x ∈ xs, 0 ≤ x) :
    prefixCost 1 1 xs + L*(max (1-xs.sum) 0)^2 ≤ V L := by
  obtain ⟨ys,ha,he⟩ := initial_clip L xs hx 1 zero_le_one
  have hb : BddAbove (attainable L) :=
    ⟨_,cap (le_max_left L 1) 0 (by simp; linarith [le_max_right L (1:ℝ)])⟩
  exact le_csSup hb ⟨ys,ha,he⟩

theorem mean_cost {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ∀ i < D.b, (D.cut (i+1):ℝ) ≤ ρ*D.cut i) (hv : 0 < v)
    (B : Ballot m) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∑ a, y a * (sampleCharge D.h B y a + D.meanCharge v S B y (B.symm a)) ≤ V (D.deepL ρ v) := by
  let z := ranked B y
  have hz (i) : 0 ≤ z i := hy _
  have hhm : D.h+0 ≤ m := by
    rw [add_zero]
    exact D.head.trans ((D.cut_mono (Nat.zero_le _) le_rfl).trans D.last)
  have e1 : ∑ a, y a * sampleCharge D.h B y a = prefixCost 1 1 ((List.range D.h).map z) := by
    have h := split_cost (D:=1) hz hhm
    rw [tailCost,range_zero,sum_empty,add_zero,← Fin.sum_univ_eq_sum_range] at h
    rw [← h,← Equiv.sum_comp B]
    simp [z,sampleCharge,bill,ranked]
  have e2 : ∑ a, y a * D.meanCharge v S B y (B.symm a) ≤ D.rest B y^2*D.deepL ρ v := by
    rw [← Equiv.sum_comp B]
    simp only [Equiv.symm_apply_apply]
    have h1 (r : Fin m) : y (B r) * D.meanCharge v S B y r ≤ D.rest B y^2/4 *
        ∑ i, (if r ∈ D.block i then (if B r ∈ S then 1/((r.val:ℝ)+1) *
          kernel v (count (member S B) r.val/(D.cut (i.val+1):ℝ)) else 0) else 0) := by
      unfold meanCharge
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun i _ => ?_
      split
      · rename_i hi
        split
        · obtain ⟨x0,x1⟩ := D.share_bounds (S:=S) B hi
          have k0 := (kernel_bounds hv x0 x1.le).1
          have h2 : y (B r) * D.gap B y r ≤ D.rest B y^2/4 := by
            unfold gap
            rcases le_total (D.rest B y - y (B r)) 0 with h | h
            · rw [max_eq_right h,mul_zero]; positivity
            · rw [max_eq_left h]; nlinarith [sq_nonneg (D.rest B y - 2*y (B r))]
          calc _ = y (B r) * D.gap B y r * (1/((r.val:ℝ)+1) *
                kernel v (count (member S B) r.val/(D.cut (i.val+1):ℝ))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)
        · simp
      · simp
    refine (sum_le_sum fun r _ => h1 r).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (D.mean_bound hρ hr hv B) (by positivity)).trans_eq (by ring)
  have e3 := price_bound (L:=D.deepL ρ v) (xs:=(List.range D.h).map z) fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact hz i
  rw [list_collected] at e3
  simp only [mul_add,sum_add_distrib]
  rw [e1]
  refine (add_le_add le_rfl e2).trans (le_trans (le_of_eq ?_) e3)
  unfold rest; ring

/-- Utility at the first ranks, and at the deep ranks for names in S. -/
def target (S : Finset (Fin m)) (B : Ballot m) (u : Fin m → ℝ) (a : Fin m) : ℝ :=
  (if (B.symm a).val < D.h then u a else 0) +
    if (D.cut 0 ≤ (B.symm a).val ∧ (B.symm a).val < D.cut D.b) ∧ a ∈ S then u a else 0

theorem meanCharge_nonneg (hv : 0 < v) (B : Ballot m) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i)
    (r : Fin m) : 0 ≤ D.meanCharge v S B y r := by
  unfold meanCharge
  refine sum_nonneg fun i _ => ?_
  split
  · rename_i hi
    split
    · obtain ⟨x0,x1⟩ := D.share_bounds (S:=S) B hi
      exact mul_nonneg (div_nonneg (D.gap_bounds B hy r).1 (by positivity)) (kernel_bounds hv x0 x1.le).1
    · exact le_rfl
  · exact le_rfl

theorem mean_gain (hv : 0 < v) {τ : ℝ} (hτ : 0 ≤ τ) (hvτ : (v:ℝ)^2 ≤ 3*τ*D.cut 0) {B : Ballot m}
    {u : Fin m → ℝ} (hu : agrees B u) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) (a : Fin m) :
    D.target S B u a - ∑ i, (y i + if i ∈ S then τ else 0) * u i ≤
      sampleCharge D.h B y a + D.meanCharge v S B y (B.symm a) := by
  have hs0 : 0 ≤ sampleCharge D.h B y a :=
    (rank_bounds (by decide) (fun i => hy _)).1
  have hm0 := D.meanCharge_nonneg (S:=S) hv B hy (B.symm a)
  have ht (i : Fin m) : 0 ≤ (if i ∈ S then τ else 0) := by split; exacts [hτ,le_rfl]
  have hsum : ∑ i, y i * u i ≤ ∑ i, (y i + if i ∈ S then τ else 0) * u i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (ht i)) (hu.1 i)
  have hh0 : D.h ≤ D.cut 0 := D.head
  set r := B.symm a with hr
  by_cases h1 : r.val < D.h
  · have h2 := head_shortfall (J:=D.h) hu hy a
    rw [← hr,if_pos h1] at h2
    have h3 : ¬((D.cut 0 ≤ r.val ∧ r.val < D.cut D.b) ∧ a ∈ S) := by omega
    unfold target
    rw [← hr,if_pos h1,if_neg h3]
    linarith
  have hneg : 0 ≤ ∑ i, (y i + if i ∈ S then τ else 0) * u i :=
    sum_nonneg fun i _ => mul_nonneg (add_nonneg (hy i) (ht i)) (hu.1 i)
  by_cases h2 : (D.cut 0 ≤ r.val ∧ r.val < D.cut D.b) ∧ a ∈ S
  · unfold target
    rw [← hr,if_neg h1,if_pos h2,zero_add]
    obtain ⟨i,hi⟩ := D.block_exists h2.1.1 h2.1.2
    have hBr : B r = a := by rw [hr]; exact B.apply_symm_apply a
    have e : D.meanCharge v S B y r = D.gap B y r/((r.val:ℝ)+1) *
        kernel v (count (member S B) r.val/(D.cut (i.val+1):ℝ)) := by
      unfold meanCharge
      rw [D.block_at hi,if_pos (hBr ▸ h2.2)]
    have h3 := ballot_shortfall hu (y:=fun i => y i + if i ∈ S then τ else 0)
      (fun i => add_nonneg (hy i) (ht i)) a
    rw [← hr] at h3
    refine h3.trans (le_trans ?_ (le_add_of_nonneg_left hs0))
    rw [e,div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    set C := count (member S B) r.val with hC
    have hr1 : (0:ℝ) < (r.val:ℝ)+1 := by positivity
    have h4 : collected (ranked B y) D.h + y a + τ*C ≤
        collected (ranked B fun i => y i + if i ∈ S then τ else 0) (r.val+1) := by
      have e1 : collected (ranked B fun i => y i + if i ∈ S then τ else 0) (r.val+1) =
          collected (ranked B y) (r.val+1) + ∑ j ∈ range (r.val+1),
            if member S B j then τ else 0 := by
        unfold collected ranked member
        rw [← sum_add_distrib]
        rfl
      have e2 : collected (ranked B y) (r.val+1) = collected (ranked B y) r.val + y a := by
        unfold collected
        rw [sum_range_succ,ranked,pos_fin,hBr]
      have e3 : collected (ranked B y) D.h ≤ collected (ranked B y) r.val :=
        sum_le_sum_of_subset_of_nonneg (range_mono (not_lt.mp h1)) fun i _ _ => hy _
      have e4 : τ*C ≤ ∑ j ∈ range (r.val+1), if member S B j then τ else 0 := by
        rw [sum_range_succ]
        have : ∑ j ∈ range r.val, (if member S B j then τ else 0) = τ*C := by
          rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl
        rw [this]
        exact le_add_of_nonneg_right (by split; exacts [hτ,le_rfl])
      rw [e1,e2]
      linarith
    obtain ⟨x0,x1⟩ := D.share_bounds (S:=S) B hi
    obtain ⟨k0,_,_,k3⟩ := kernel_bounds hv x0 x1.le
    have hc0 : (0:ℝ) < D.cut (i.val+1) := Nat.cast_pos.mpr (D.next_pos i)
    have h5 : 1 - τ*C ≤ kernel v (C/(D.cut (i.val+1):ℝ)) := by
      refine le_trans ?_ k3
      have h6 : (D.cut 0:ℝ) ≤ D.cut (i.val+1) :=
        Nat.cast_le.mpr (D.cut_mono (Nat.zero_le _) (Nat.succ_le_of_lt i.isLt))
      have h7 : ((v:ℝ)^2-1)*((C:ℝ)/(D.cut (i.val+1):ℝ))/3 ≤ τ*C := by
        rw [mul_div_assoc',div_div,div_le_iff₀ (by positivity)]
        have : (0:ℝ) ≤ C := Nat.cast_nonneg _
        have h8 : (v:ℝ)^2-1 ≤ 3*τ*D.cut (i.val+1) := by
          have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 3*τ)
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h8 this]
      linarith
    obtain ⟨g0,g1⟩ := D.gap_bounds B hy r
    refine max_le ?_ (mul_nonneg g0 k0)
    have h6 : 1 - collected (ranked B y) D.h - y a ≤ D.gap B y r := by
      unfold gap rest
      rw [hBr]
      exact (sub_le_sub_right (le_max_left _ _) _).trans (le_max_left _ _)
    have hCτ : 0 ≤ τ*C := by positivity
    have h7 := mul_le_mul_of_nonneg_left h5 g0
    nlinarith [mul_nonneg (sub_nonneg.mpr g1) hCτ]
  · unfold target
    rw [← hr,if_neg h1,if_neg h2]
    linarith

#print axioms JointRanks.Degree.Plan.mean_cost
#print axioms JointRanks.Degree.Plan.mean_gain
end JointRanks.Degree.Plan
