import HideColumn

/-! Column totals and the welfare of the rivals on ballots that hide a name. -/
noncomputable section
namespace JointRanks.Hide
open Finset Equiv JointRanks.Reading JointRanks.Rare
open JointRanks.Rankings (Voter later gain later_nonneg)
variable {r L o b m d T : ℕ} {k : Fin r → ℕ} {P α : ℕ → ℕ → ℝ} {A : Finset (Fin L)}

/-- Mean utility of a hidden name that stands alone, summed over its places. -/
def solo (r b : ℕ) (q : ℝ) : ℝ := q * ∑ p ∈ range b, 1/((r:ℝ)+p+1)

theorem top_range (hb : b ≤ L) (f : ℕ → ℝ) : ∑ p ∈ top L b, f p.val = ∑ p ∈ range b, f p := by
  refine sum_nbij (fun p : Fin L => p.val) ?_ ?_ ?_ fun p _ => rfl
  · intro p hp; exact mem_range.mpr (mem_filter.mp hp).2
  · intro p _ q _ h; exact Fin.ext h
  · intro p hp
    have hp := mem_range.mp (mem_coe.mp hp)
    exact ⟨⟨p,hp.trans_le hb⟩,mem_coe.mpr (mem_filter.mpr ⟨mem_univ _,hp⟩),rfl⟩

/-- Total weight of the rivals. -/
def total (k : Fin r → ℕ) (A : Finset (Fin L)) (x : Fin r → ℝ) (y : ℝ) : ℝ :=
  ∑ i, k i*x i + A.card*y

variable (R : Room r L o b k P α A) {x : Fin r → ℝ} {y : ℝ}

theorem solo_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ solo r b q :=
  mul_nonneg hq (sum_nonneg fun p _ => by positivity)

/-- Short prefixes of the rivals from the groups. -/
def brief (v : Voter k × Perm (Fin L)) (a : Σ i, Fin (k i)) (c : Cand k L o) (b : ℕ) : ℝ :=
  if v.1 a.1 = a.2 then
    (if level b v.1 ((turn k o v.2).symm c) ≤ a.1.val then 1/((a.1.val:ℝ)+1) else 0) else 0

/-- Short prefixes of a hidden rival. -/
def lone (v : Voter k × Perm (Fin L)) (a : {a // a ∈ A}) (c : Cand k L o) (b : ℕ) : ℝ :=
  if Alone b A a.1 v.2 then (if level b v.1 ((turn k o v.2).symm c) ≤ r+(v.2.symm a.1).val then
    1/((r:ℝ)+(v.2.symm a.1).val+1) else 0) else 0

include R in
/-- A column is the sum of the short and the long prefixes. -/
theorem column_parts (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) (c : Cand k L o) {B S U : ℝ}
    (hB : ∀ θ : Rival k A, mean k (order b P α A θ) (fun v => long o b v c) ≤ B)
    (hS : ∑ a : Σ i, Fin (k i), x a.1 * mean k (order b P α A (.inl a : Rival k A))
      (fun v => brief v a c b) ≤ S)
    (hU : ∀ a : {a // a ∈ A}, mean k (order b P α A (.inr a : Rival k A))
      (fun v => lone v a c b) ≤ U) :
    ∑ θ : Rival k A, price x y θ *
      mean k (order b P α A θ) (fun v => share b (bar b A θ v) v c) ≤
        S + y*A.card*U + total k A x y*B := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ a : Σ i, Fin (k i), price x y (.inl a : Rival k A) *
      mean k (order b P α A (.inl a : Rival k A)) (fun v => share b (bar b A (.inl a) v) v c) ≤
      S + (∑ i, k i*x i)*B := by
    have h2 : ∑ a : Σ i, Fin (k i), x a.1 * B = (∑ i, k i*x i)*B := by
      rw [Fintype.sum_sigma,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      change ∑ _a : Fin (k i), x i * B = _
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    rw [← h2]
    refine le_trans ?_ (add_le_add_left hS _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun a _ => ?_
    change x a.1 * _ ≤ _
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hx _)
    refine (mean_mono (order_nonneg R _) (share_group (A:=A) a · c)).trans ?_
    rw [mean_add]
    exact add_le_add_right (hB _) _
  have h2 : ∑ a : {a // a ∈ A}, price x y (.inr a : Rival k A) *
      mean k (order b P α A (.inr a : Rival k A)) (fun v => share b (bar b A (.inr a) v) v c) ≤
      A.card*(y*(U+B)) := by
    have h3 : ∑ _a : {a // a ∈ A}, y*(U+B) = A.card*(y*(U+B)) := by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    rw [← h3]
    refine sum_le_sum fun a _ => ?_
    change y * _ ≤ _
    refine mul_le_mul_of_nonneg_left ?_ hy
    refine (mean_mono (order_nonneg R _) (share_hidden (k:=k) R.pool a · c)).trans ?_
    rw [mean_add]
    exact add_le_add (hU a) (hB _)
  refine (add_le_add h1 h2).trans_eq ?_
  unfold total; ring

include R

theorem mean_const (θ : Rival k A) (B : ℝ) : mean k (order b P α A θ) (fun _ => B) = B := by
  have h := mean_pool (ρ:=order b P α A θ) R.groups fun _ => B
  rw [h,← sum_mul,order_total R,one_mul]

theorem long_any (θ : Rival k A) (c : Cand k L o) :
    mean k (order b P α A θ) (fun v => long o b v c) ≤ 1/((r+b+o:ℕ):ℝ) :=
  (mean_mono (order_nonneg R θ) fun v => long_le v c).trans_eq (mean_const R θ _)

theorem long_group (θ : Rival k A) (a : Σ i, Fin (k i)) :
    mean k (order b P α A θ) (fun v => long o b v (.inl a : Cand k L o)) ≤
      1/(k a.1:ℝ)*(1/((r+b+o:ℕ):ℝ)) := by
  have h := mean_pick (ρ:=order b P α A θ) R.groups a.1 a.2 fun _ => 1/((r+b+o:ℕ):ℝ)
  rw [← sum_mul,order_total R,one_mul] at h
  rw [← h]
  refine mean_mono (order_nonneg R θ) fun v => ?_
  change (if (if v.1 a.1 = a.2 then a.1.val else r+b+1) ≤ r+b then 1/((r+b+o:ℕ):ℝ) else 0) ≤ _
  by_cases h : v.1 a.1 = a.2
  · simp only [h,if_true,one_mul]
    split
    · exact le_rfl
    · positivity
  · simp only [h,if_false,zero_mul]
    rw [if_neg (by omega)]

theorem long_hidden (θ : Rival k A) (c : Fin L) {β : ℝ} (hβ : weightOf b P α A θ {c} ≤ β) :
    mean k (order b P α A θ) (fun v => long o b v (.inr (.inl c) : Cand k L o)) ≤
      b*β*(1/((r+b+o:ℕ):ℝ)) := by
  let D : ℝ := 1/((r+b+o:ℕ):ℝ)
  have hD : 0 ≤ D := by positivity
  have h1 (v : Voter k × Perm (Fin L)) : long o b v (.inr (.inl c) : Cand k L o) ≤
      ∑ p ∈ top L b, (if v.2 p = c then 1 else 0) * D := by
    change (if (if (v.2.symm c).val < b then r+(v.2.symm c).val else r+b+1) ≤ r+b then D else 0) ≤ _
    by_cases h : (v.2.symm c).val < b
    · rw [at_place (φ:=fun _ => D) (mem_lead.mpr ⟨v.2.symm c,h,Equiv.apply_symm_apply _ _⟩),
        if_pos h,if_pos (by omega)]
    · rw [if_neg h,if_neg (by omega)]
      exact sum_nonneg fun p _ => mul_nonneg (by split <;> norm_num) hD
  refine (mean_mono (order_nonneg R θ) h1).trans ?_
  rw [mean_pool (ρ:=order b P α A θ) R.groups fun G => ∑ p ∈ top L b, (if G p = c then 1 else 0)*D]
  simp only [mul_sum]
  rw [sum_comm]
  have h2 : ∀ p ∈ top L b, ∑ G, order b P α A θ G * ((if G p = c then 1 else 0)*D) ≤ β*D :=
    fun p hp => by
      simp only [← mul_assoc]
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ hD
      exact (fill_one R.pool (weight_step R θ) (mem_filter.mp hp).2 c).trans_le hβ
  refine (sum_le_sum h2).trans_eq ?_
  rw [sum_const,top_card R.pool,nsmul_eq_mul]
  ring

omit R in
/-- Short prefixes of the groups reach only members of the groups. -/
theorem brief_other (c : Fin L ⊕ Fin o) : ∑ a : Σ i, Fin (k i), x a.1 *
    mean k (order b P α A (.inl a : Rival k A)) (fun v => brief v a (.inr c : Cand k L o) b) ≤ 0 := by
  refine le_of_eq (sum_eq_zero fun a _ => ?_)
  have h : ∀ v : Voter k × Perm (Fin L), brief v a (.inr c : Cand k L o) b = 0 := fun v => by
    have ha := a.1.isLt
    unfold brief
    rcases c with c | c
    · change (if v.1 a.1 = a.2 then (if (if (v.2.symm c).val < b then r+(v.2.symm c).val else
        r+b+1) ≤ a.1.val then 1/((a.1.val:ℝ)+1) else 0) else 0) = 0
      split
      · rw [if_neg (by split <;> omega)]
      · rfl
    · change (if v.1 a.1 = a.2 then (if r+b ≤ a.1.val then 1/((a.1.val:ℝ)+1) else 0) else 0) = 0
      split
      · rw [if_neg (by omega)]
      · rfl
  simp only [h]
  unfold mean
  simp

theorem brief_group (_hx : ∀ i, 0 ≤ x i) (c : Σ i, Fin (k i)) : ∑ a : Σ i, Fin (k i), x a.1 *
    mean k (order b P α A (.inl a : Rival k A)) (fun v => brief v a (.inl c : Cand k L o) b) ≤
      1/(k c.1:ℝ)*later x c.1 := by
  -- the law does not depend on the rival
  let ρ : Perm (Fin L) → ℝ := fillLaw b (flagW b P A)
  have hρ (a : Σ i, Fin (k i)) : order b P α A (.inl a : Rival k A) = ρ := rfl
  have h0 (G) : 0 ≤ ρ G := fillLaw_nonneg R.pool (flag_nonneg R.flags A) G
  have h1 : ∑ G, ρ G = 1 :=
    fill_total R.pool (fun N hN => flag_step R.flags R.hidden.le R.fillers hN) (flag_empty R.flags A)
  have h2 : ∑ a : Σ i, Fin (k i), x a.1 *
      mean k (order b P α A (.inl a : Rival k A)) (fun v => brief v a (.inl c : Cand k L o) b) =
      mean k ρ fun v => ∑ a : Σ i, Fin (k i), x a.1 * brief v a (.inl c : Cand k L o) b := by
    simp only [hρ,mean,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun a _ => by ring
  rw [h2]
  have h3 := mean_pick (ρ:=ρ) R.groups c.1 c.2 fun _ => later x c.1
  rw [← sum_mul,h1,one_mul] at h3
  rw [← h3]
  refine mean_mono h0 fun v => ?_
  rw [Fintype.sum_sigma]
  have h4 (i : Fin r) : ∑ a : Fin (k i), x i * brief v ⟨i,a⟩ (.inl c : Cand k L o) b =
      x i * (if (if v.1 c.1 = c.2 then c.1.val else r+b+1) ≤ i.val then 1/((i.val:ℝ)+1) else 0) := by
    rw [← mul_sum]
    congr 1
    have h5 (a : Fin (k i)) : brief v ⟨i,a⟩ (.inl c : Cand k L o) b = if v.1 i = a then
      (if (if v.1 c.1 = c.2 then c.1.val else r+b+1) ≤ i.val then 1/((i.val:ℝ)+1) else 0) else 0 := rfl
    simp only [h5]
    simp
  simp only [h4]
  by_cases h : v.1 c.1 = c.2
  · simp only [h,if_true,one_mul]
    unfold later
    refine sum_le_sum fun i _ => ?_
    by_cases h5 : c.1 ≤ i
    · rw [if_pos (Fin.le_def.mp h5),if_pos h5]; exact le_of_eq (by ring)
    · rw [if_neg fun e => h5 (Fin.le_def.mpr e),if_neg h5,mul_zero]
  · simp only [h,if_false,zero_mul]
    refine le_of_eq (sum_eq_zero fun i _ => ?_)
    rw [if_neg (by have := i.isLt; omega),mul_zero]

theorem solo_sum (a : {a // a ∈ A}) :
    ∑ G, order b P α A (.inr a : Rival k A) G *
      (if Alone b A a.1 G then 1/((r:ℝ)+(G.symm a.1).val+1) else 0) = solo r b (α 0 (b-1)) := by
  rw [alone_mean R a fun p => 1/((r:ℝ)+p.val+1)]
  unfold solo
  rw [top_range R.pool fun p => 1/((r:ℝ)+p+1)]

theorem lone_group (a : {a // a ∈ A}) (c : Σ i, Fin (k i)) :
    mean k (order b P α A (.inr a : Rival k A)) (fun v => lone v a (.inl c : Cand k L o) b) ≤
      1/(k c.1:ℝ)*solo r b (α 0 (b-1)) := by
  rw [← solo_sum R a,← mean_pick R.groups c.1 c.2]
  refine mean_mono (order_nonneg R _) fun v => ?_
  change (if Alone b A a.1 v.2 then (if (if v.1 c.1 = c.2 then c.1.val else r+b+1) ≤
    r+(v.2.symm a.1).val then 1/((r:ℝ)+(v.2.symm a.1).val+1) else 0) else 0) ≤ _
  by_cases h : Alone b A a.1 v.2
  · obtain ⟨i,hi,hia⟩ := mem_lead.mp h.1
    have h1 : (v.2.symm a.1).val < b := by
      rw [show v.2.symm a.1 = i by rw [← hia,Equiv.symm_apply_apply]]; exact hi
    simp only [h,if_true]
    by_cases h2 : v.1 c.1 = c.2
    · simp only [h2,if_true,one_mul]
      split
      · exact le_rfl
      · positivity
    · simp only [h2,if_false,zero_mul]
      rw [if_neg (by omega)]
  · simp [h]

omit R in
theorem lone_out (a : {a // a ∈ A}) (c : Fin o) :
    mean k (order b P α A (.inr a : Rival k A)) (fun v => lone v a (.inr (.inr c) : Cand k L o) b) ≤
      0 := by
  have h : ∀ v : Voter k × Perm (Fin L), lone v a (.inr (.inr c) : Cand k L o) b = 0 := fun v => by
    change (if Alone b A a.1 v.2 then (if r+b ≤ r+(v.2.symm a.1).val then
      1/((r:ℝ)+(v.2.symm a.1).val+1) else 0) else 0) = 0
    by_cases h : Alone b A a.1 v.2
    · obtain ⟨i,hi,hia⟩ := mem_lead.mp h.1
      have h1 : (v.2.symm a.1).val < b := by
        rw [show v.2.symm a.1 = i by rw [← hia,Equiv.symm_apply_apply]]; exact hi
      rw [if_pos h,if_neg (by omega)]
    · rw [if_neg h]
  simp only [h]
  unfold mean
  simp

/-- A lone hidden rival gives nothing to the other hidden names. -/
theorem lone_hidden (a : {a // a ∈ A}) {c : Fin L} (hc : c ∈ A) :
    mean k (order b P α A (.inr a : Rival k A)) (fun v => lone v a (.inr (.inl c) : Cand k L o) b) ≤
      if a.1 = c then solo r b (α 0 (b-1)) else 0 := by
  by_cases hac : a.1 = c
  · rw [if_pos hac,← solo_sum R a,← mean_pool R.groups]
    refine mean_mono (order_nonneg R _) fun v => ?_
    unfold lone
    split
    · split
      · exact le_rfl
      · positivity
    · exact le_rfl
  · rw [if_neg hac]
    have h : ∀ v : Voter k × Perm (Fin L), lone v a (.inr (.inl c) : Cand k L o) b = 0 := fun v => by
      change (if Alone b A a.1 v.2 then (if (if (v.2.symm c).val < b then r+(v.2.symm c).val else
        r+b+1) ≤ r+(v.2.symm a.1).val then 1/((r:ℝ)+(v.2.symm a.1).val+1) else 0) else 0) = 0
      by_cases h : Alone b A a.1 v.2
      · obtain ⟨i,hi,hia⟩ := mem_lead.mp h.1
        have h1 : (v.2.symm a.1).val < b := by
          rw [show v.2.symm a.1 = i by rw [← hia,Equiv.symm_apply_apply]]; exact hi
        have h2 : ¬ (v.2.symm c).val < b := fun h3 => by
          have h4 : c ∈ lead b v.2 ∩ A.erase a.1 := mem_inter.mpr
            ⟨mem_lead.mpr ⟨_,h3,Equiv.apply_symm_apply _ _⟩,mem_erase.mpr ⟨fun e => hac e.symm,hc⟩⟩
          rw [h.2] at h4
          exact notMem_empty _ h4
        rw [if_pos h,if_neg h2,if_neg (by omega)]
      · rw [if_neg h]
    simp only [h]
    unfold mean
    simp

theorem lone_filler (a : {a // a ∈ A}) {c : Fin L} (hc : c ∈ Aᶜ) :
    mean k (order b P α A (.inr a : Rival k A)) (fun v => lone v a (.inr (.inl c) : Cand k L o) b) ≤
      α 0 (b-1)*b/Aᶜ.card := by
  have hb := R.block
  have hq : 0 ≤ α 0 (b-1) := R.flags.apos 0 (b-1) (by omega)
  have h1 := before_mean R a hc (φ:=fun p => 1/((r:ℝ)+p.val+1)) (fun p => by positivity) hq
  rw [← mean_pool R.groups] at h1
  refine (mean_mono (order_nonneg R _) fun v => ?_).trans (h1.trans ?_)
  · change (if Alone b A a.1 v.2 then (if (if (v.2.symm c).val < b then r+(v.2.symm c).val else
      r+b+1) ≤ r+(v.2.symm a.1).val then 1/((r:ℝ)+(v.2.symm a.1).val+1) else 0) else 0) ≤ _
    by_cases h : Alone b A a.1 v.2
    · obtain ⟨i,hi,hia⟩ := mem_lead.mp h.1
      have h1 : (v.2.symm a.1).val < b := by
        rw [show v.2.symm a.1 = i by rw [← hia,Equiv.symm_apply_apply]]; exact hi
      rw [if_pos h,if_pos h]
      by_cases h2 : (v.2.symm c).val ≤ (v.2.symm a.1).val
      · rw [if_pos (Fin.le_def.mpr h2),if_pos (show (v.2.symm c).val < b by omega),
          if_pos (by omega)]
      · rw [if_neg (by split <;> omega)]
        split
        · positivity
        · exact le_rfl
    · rw [if_neg h,if_neg h]
  · have h2 : ∑ p ∈ top L b, (p.val:ℝ)*(1/((r:ℝ)+p.val+1)) ≤ b := by
      have h3 : ∑ _p ∈ top L b, (1:ℝ) = b := by simp [top_card R.pool]
      rw [← h3]
      refine sum_le_sum fun p _ => ?_
      rw [mul_one_div,div_le_one (by positivity)]
      have : (0:ℝ) ≤ r := Nat.cast_nonneg _
      linarith
    calc _ ≤ α 0 (b-1)/Aᶜ.card * b := mul_le_mul_of_nonneg_left h2 (div_nonneg hq (Nat.cast_nonneg _))
      _ = _ := by ring

#print axioms JointRanks.Hide.column_parts
#print axioms JointRanks.Hide.lone_filler
#print axioms JointRanks.Hide.brief_group
end JointRanks.Hide
