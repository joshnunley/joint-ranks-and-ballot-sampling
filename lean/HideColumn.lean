import HideMean
import RankingLimit

/-! Weighted column sums on ballots that hide a name. -/
noncomputable section
namespace JointRanks.Hide
open Finset Equiv JointRanks.Reading JointRanks.Rare
open JointRanks.Rankings (Voter later gain later_nonneg)
variable {r L o b m d T : ℕ} {k : Fin r → ℕ} {P α : ℕ → ℕ → ℝ} {A : Finset (Fin L)}

/-- Sizes of the block, the pool and the hidden group. -/
structure Room (r L o b : ℕ) (k : Fin r → ℕ) (P α : ℕ → ℕ → ℝ) (A : Finset (Fin L)) : Prop where
  groups : ∀ i, 0 < k i
  pool : b ≤ L
  out : 0 < o
  hidden : b < A.card
  fillers : b ≤ Aᶜ.card
  flags : Flags b P α
  block : 0 < b

variable (R : Room r L o b k P α A)
include R

theorem order_nonneg (θ : Rival k A) (G : Perm (Fin L)) : 0 ≤ order b P α A θ G := by
  refine fillLaw_nonneg R.pool (fun N => ?_) G
  rcases θ with a | a
  · exact flag_nonneg R.flags A N
  · exact favor_nonneg R.flags a.2 N

theorem weight_step (θ : Rival k A) (N : Finset (Fin L)) (hN : N.card < b) :
    ∑ c ∈ univ \ N, weightOf b P α A θ (insert c N) = weightOf b P α A θ N := by
  rcases θ with a | a
  · exact flag_step R.flags R.hidden.le R.fillers hN
  · exact favor_step R.flags a.2 R.hidden R.fillers hN

theorem order_total (θ : Rival k A) : ∑ G, order b P α A θ G = 1 := by
  refine fill_total R.pool (weight_step R θ) ?_
  rcases θ with a | a
  · exact flag_empty R.flags A
  · exact favor_empty R.flags A a.1

omit R in
theorem at_place {a : Fin L} {G : Perm (Fin L)} (ha : a ∈ lead b G) (φ : Fin L → ℝ) :
    ∑ p ∈ top L b, (if G p = a then 1 else 0) * φ p = φ (G.symm a) := by
  obtain ⟨i,hi,hia⟩ := mem_lead.mp ha
  have h1 (p : Fin L) : G p = a ↔ p = G.symm a := (Equiv.eq_symm_apply _).symm
  simp only [h1,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq',if_pos]
  rw [show G.symm a = i by rw [← hia,Equiv.symm_apply_apply]]
  exact mem_filter.mpr ⟨mem_univ _,hi⟩

/-- Mean of a function of the place at which a stands alone. -/
theorem alone_mean (a : {a // a ∈ A}) (φ : Fin L → ℝ) :
    ∑ G, order b P α A (.inr a : Rival k A) G *
        (if Alone b A a.1 G then φ (G.symm a.1) else 0) = α 0 (b-1) * ∑ p ∈ top L b, φ p := by
  have h1 (G : Perm (Fin L)) : order b P α A (.inr a : Rival k A) G *
      (if Alone b A a.1 G then φ (G.symm a.1) else 0) =
      ∑ p ∈ top L b, (fillLaw b (aloneW b (α 0 (b-1)) A a.1) G * if G p = a.1 then 1 else 0) * φ p := by
    have h2 := alone_law (P:=P) (α:=α) R.pool a.2 G
    simp only [mul_assoc]
    rw [← mul_sum,← h2]
    change fillLaw b (favorW b P α A a.1) G * _ = _
    by_cases h : Alone b A a.1 G
    · rw [if_pos h,if_pos h,mul_one,at_place h.1]
    · rw [if_neg h,if_neg h]; simp
  simp only [h1]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_mul,alone_place R.pool R.fillers a.2 _ (mem_filter.mp hp).2]

/-- A name outside the group rarely stands before a lone member. -/
theorem before_mean (a : {a // a ∈ A}) {c : Fin L} (hc : c ∈ Aᶜ) {φ : Fin L → ℝ}
    (hφ : ∀ p, 0 ≤ φ p) (hq : 0 ≤ α 0 (b-1)) :
    ∑ G, order b P α A (.inr a : Rival k A) G *
        (if Alone b A a.1 G then (if G.symm c ≤ G.symm a.1 then φ (G.symm a.1) else 0) else 0) ≤
      α 0 (b-1)/Aᶜ.card * ∑ p ∈ top L b, p.val * φ p := by
  have hac : a.1 ≠ c := fun e => mem_compl.mp hc (e ▸ a.2)
  let f (G : Perm (Fin L)) : ℝ := fillLaw b (aloneW b (α 0 (b-1)) A a.1) G
  have hf (G) : 0 ≤ f G := fillLaw_nonneg R.pool (alone_nonneg hq A a.1) G
  have h1 (G : Perm (Fin L)) : order b P α A (.inr a : Rival k A) G *
      (if Alone b A a.1 G then (if G.symm c ≤ G.symm a.1 then φ (G.symm a.1) else 0) else 0) ≤
      ∑ p ∈ top L b, ∑ j ∈ Iio p, (f G * if G p = a.1 ∧ G j = c then 1 else 0) * φ p := by
    have h0 : 0 ≤ ∑ p ∈ top L b, ∑ j ∈ Iio p, (f G * if G p = a.1 ∧ G j = c then 1 else 0) * φ p :=
      sum_nonneg fun p _ => sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hf G) (by split <;> norm_num)) (hφ p)
    by_cases h : Alone b A a.1 G
    swap
    · rw [if_neg h,mul_zero]; exact h0
    by_cases h2 : G.symm c ≤ G.symm a.1
    swap
    · rw [if_pos h,if_neg h2,mul_zero]; exact h0
    have h3 := alone_law (P:=P) (α:=α) R.pool a.2 G
    rw [if_pos h,mul_one] at h3
    rw [if_pos h,if_pos h2]
    have h4 : G.symm c < G.symm a.1 := lt_of_le_of_ne h2 fun e => hac (G.symm.injective e).symm
    obtain ⟨i,hi,hia⟩ := mem_lead.mp h.1
    have h5 : G.symm a.1 ∈ top L b := by
      rw [show G.symm a.1 = i by rw [← hia,Equiv.symm_apply_apply]]
      exact mem_filter.mpr ⟨mem_univ _,hi⟩
    refine le_trans (le_of_eq ?_) ((single_le_sum (f:=fun j => (f G *
      if G (G.symm a.1) = a.1 ∧ G j = c then 1 else 0) * φ (G.symm a.1)) (fun j _ =>
        mul_nonneg (mul_nonneg (hf G) (by split <;> norm_num)) (hφ _)) (mem_Iio.mpr h4)).trans
      (single_le_sum (f:=fun p => ∑ j ∈ Iio p, (f G * if G p = a.1 ∧ G j = c then 1 else 0) * φ p)
        (fun p _ => sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (hf G) (by split <;> norm_num)) (hφ p)) h5))
    simp only [Equiv.apply_symm_apply,and_self,if_true,mul_one]
    have h6 : order b P α A (.inr a : Rival k A) G = f G := h3
    rw [h6]
  refine (sum_le_sum fun G _ => h1 G).trans (le_of_eq ?_)
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_comm]
  have hpb := (mem_filter.mp hp).2
  have h2 : ∀ j ∈ Iio p, ∑ G, (f G * if G p = a.1 ∧ G j = c then 1 else 0) * φ p =
      α 0 (b-1)/Aᶜ.card * φ p := fun j hj => by
    have hj := mem_Iio.mp hj
    rw [← sum_mul,alone_pair R.pool R.fillers a.2 hc _ hpb
      (lt_trans (Fin.lt_def.mp hj) hpb) hj.ne']
  rw [sum_congr rfl h2,sum_const,Fin.card_Iio,nsmul_eq_mul]
  ring

omit R

def long (o b : ℕ) (v : Voter k × Perm (Fin L)) (c : Cand k L o) : ℝ :=
  if level b v.1 ((turn k o v.2).symm c) ≤ r+b then 1/((r+b+o:ℕ):ℝ) else 0

theorem long_le (v : Voter k × Perm (Fin L)) (c : Cand k L o) :
    long o b v c ≤ 1/((r+b+o:ℕ):ℝ) := by
  unfold long; split
  · exact le_rfl
  · positivity

theorem long_nonneg (v : Voter k × Perm (Fin L)) (c : Cand k L o) : 0 ≤ long o b v c := by
  unfold long; split <;> positivity

theorem share_group (a : Σ i, Fin (k i)) (v : Voter k × Perm (Fin L)) (c : Cand k L o) :
    share b (bar b A (.inl a) v) v c ≤ (if v.1 a.1 = a.2 then
      (if level b v.1 ((turn k o v.2).symm c) ≤ a.1.val then 1/((a.1.val:ℝ)+1) else 0) else 0) +
        long o b v c := by
  have h0 := long_nonneg (b:=b) v c
  change share b (if v.1 a.1 = a.2 then a.1.val else r+b) v c ≤ _
  by_cases h : v.1 a.1 = a.2
  · rw [if_pos h,if_pos h]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right h0)
    unfold share size
    rw [if_pos (show a.1.val < r+b by have := a.1.isLt; omega)]
    push_cast; rfl
  · rw [if_neg h,if_neg h,zero_add]
    unfold share size long
    rw [if_neg (lt_irrefl _)]

theorem share_hidden (_hb : b ≤ L) (a : {a // a ∈ A}) (v : Voter k × Perm (Fin L))
    (c : Cand k L o) :
    share b (bar b A (.inr a) v) v c ≤ (if Alone b A a.1 v.2 then
      (if level b v.1 ((turn k o v.2).symm c) ≤ r+(v.2.symm a.1).val then
        1/((r:ℝ)+(v.2.symm a.1).val+1) else 0) else 0) + long o b v c := by
  have h0 := long_nonneg (b:=b) v c
  change share b (if Alone b A a.1 v.2 then r+(v.2.symm a.1).val else r+b) v c ≤ _
  by_cases h : Alone b A a.1 v.2
  · rw [if_pos h,if_pos h]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right h0)
    obtain ⟨i,hi,hia⟩ := mem_lead.mp h.1
    have h1 : (v.2.symm a.1).val < b := by
      rw [show v.2.symm a.1 = i by rw [← hia,Equiv.symm_apply_apply]]; exact hi
    unfold share size
    rw [if_pos (show r+(v.2.symm a.1).val < r+b by omega)]
    push_cast; rfl
  · rw [if_neg h,if_neg h,zero_add]
    unfold share size long
    rw [if_neg (lt_irrefl _)]

#print axioms JointRanks.Hide.alone_mean
#print axioms JointRanks.Hide.before_mean
#print axioms JointRanks.Hide.share_hidden
end JointRanks.Hide
