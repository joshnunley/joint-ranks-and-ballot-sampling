import SizeElection

/-! Welfare in the elections of order one. The rival earns the harmonic sum in every round.
Every other column is bounded. -/
noncomputable section
namespace JointRanks.Size
open Finset Equiv JointRanks.Reading
variable {g b u R : ℕ} (hb : b ≤ u) [NeZero b] (φ : Fin R × Fin b → Perm (Fin u))

/-- Place among the first b after reversal. -/
def rank (o : Bool) : Perm (Fin b) := if o then Fin.revPerm else Equiv.refl _

omit [NeZero b] in
theorem num_flip (o : Bool) (j : Fin b) :
    num ((flip hb o).symm (.inr (Fin.castLE hb j) : Slot g b u)) = (rank o j).val := by
  cases o
  · exact num_filler _
  · refine (num_back hb _).trans ?_
    rw [if_pos (by simp)]
    simp [rank]; omega

omit [NeZero b] in
theorem flip_active (o : Bool) (c : Fin g × Fin b) : ∃ c' : Fin g × Fin b,
    (flip hb o).symm (.inl c : Slot g b u) = .inl c' := by
  cases o
  · exact ⟨c,rfl⟩
  · exact ⟨(c.1,c.2.rev),rfl⟩

omit [NeZero b] in
theorem active_late (o : Bool) (c : Fin g × Fin b) :
    u ≤ num ((flip hb o).symm (.inl c : Slot g b u)) := by
  obtain ⟨c',h⟩ := flip_active hb o c
  rw [h]
  exact (num_active c'.1 c'.2).ge.trans' (Nat.le_add_right _ _)

/-- Length of the prefix that shares the utility. -/
def cut (a : Fin g × Fin b) (v : Main R g b) : ℕ := match v.2.2 with
  | none => (rank v.2.1 (spot a v.1).2).val+1
  | some _ => u

/-- Utility of the name c. -/
def pay (a : Fin g × Fin b) (v : Main R g b) (c : Slot g b u) : ℝ :=
  if num ((moved hb φ a v).symm c) < cut (u:=u) a v then 1/(cut (u:=u) a v:ℝ) else 0

theorem pay_even (a : Fin g × Fin b) (v : Main R g b) (c : Slot g b u) :
    even (cut (u:=u) a v) (vote (moved hb φ a v)) (place g b u c) = pay hb φ a v c := even_vote _ _ _

include hb in
theorem cut_pos (a : Fin g × Fin b) (v : Main R g b) : 0 < cut (u:=u) a v := by
  have h1 : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  obtain ⟨t,o,_ | h⟩ := v
  · exact Nat.succ_pos _
  · exact h1.trans_le hb

include hb in
omit [NeZero b] in
theorem cut_le (a : Fin g × Fin b) (v : Main R g b) : cut (u:=u) a v ≤ u := by
  obtain ⟨t,o,_ | h⟩ := v
  · have := (rank o (spot a t).2).isLt
    change (rank o (spot a t).2).val+1 ≤ u
    omega
  · exact le_rfl

theorem pay_nonneg (a : Fin g × Fin b) (v : Main R g b) (c : Slot g b u) : 0 ≤ pay hb φ a v c := by
  unfold pay; split <;> positivity

theorem pay_long (a : Fin g × Fin b) (t : Fin R × Fin b) (o : Bool) (h : Fin g) (c : Slot g b u) :
    pay hb φ a (t,o,some h) c ≤ 1/(u:ℝ) := by
  unfold pay
  split
  · exact le_rfl
  · positivity

theorem pay_group (a c : Fin g × Fin b) (t : Fin R × Fin b) (o : Bool) (h : Fin g) :
    pay hb φ a (t,o,some h) (.inl c) ≤ if h = c.1 then 1/(u:ℝ) else 0 := by
  split
  · exact pay_long hb φ a t o h _
  · rename_i hh
    refine le_of_eq (if_neg (not_lt.mpr ?_))
    change u ≤ _
    by_cases h1 : h = a.1
    · subst h1
      have h2 : ((c.1,c.2-t.2) : Fin g × Fin b) ≠ spot a t := fun e => hh (congrArg Prod.fst e).symm
      rw [moved_own,round_active,link_active hb (Ne.symm hh),cross_active hb h2]
      exact active_late hb o _
    · rw [moved_other hb φ h1,round_active,link_active hb (Ne.symm hh)]
      exact active_late hb o _

theorem pay_active (a c : Fin g × Fin b) (t : Fin R × Fin b) (o : Bool) :
    pay hb φ a (t,o,none) (.inl c) =
      if c = a then 1/((rank o (a.2-t.2)).val+1:ℝ) else 0 := by
  unfold pay
  rw [moved_none,round_active]
  by_cases h : c = a
  · subst h
    have h1 := cross_own (u:=u) hb (spot c t)
    rw [if_pos rfl,show ((c.1,c.2-t.2) : Fin g × Fin b) = spot c t from rfl,h1,num_flip]
    change (if (rank o (spot c t).2).val < (rank o (spot c t).2).val+1 then
      1/(((rank o (spot c t).2).val+1:ℕ):ℝ) else 0) = _
    rw [if_pos (Nat.lt_succ_self _)]
    push_cast; rfl
  · rw [if_neg h]
    have h2 : ((c.1,c.2-t.2) : Fin g × Fin b) ≠ spot a t := fun e => h (by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      exact Prod.ext e1 (sub_left_injective e2))
    rw [cross_active hb h2]
    refine if_neg (not_lt.mpr ?_)
    have h3 := active_late (u:=u) hb o (c.1,c.2-t.2)
    have h4 := cut_le hb a (t,o,none)
    exact h4.trans h3

theorem pay_filler (a : Fin g × Fin b) (f : Fin u) (t : Fin R × Fin b) (o : Bool) :
    pay hb φ a (t,o,none) (.inr f) ≤
      if num ((flip hb o).symm (.inr ((φ t).symm f) : Slot g b u)) < (rank o (a.2-t.2)).val
        then 1/((rank o (a.2-t.2)).val+1:ℝ) else 0 := by
  unfold pay
  rw [moved_none,round_filler]
  by_cases h : (φ t).symm f = Fin.castLE hb (spot a t).2
  · rw [h,cross_top hb (spot a t),if_neg]
    · split <;> positivity
    · exact not_lt.mpr ((cut_le hb a (t,o,none)).trans (active_late hb o _))
  · rw [cross_filler hb h]
    have h1 : num ((flip hb o).symm (.inr ((φ t).symm f) : Slot g b u)) ≠ (rank o (a.2-t.2)).val := by
      rw [← num_flip (g:=g) hb o]
      exact fun e => h (Sum.inr_injective ((flip hb o).symm.injective (num_injective e)))
    change (if _ < (rank o (a.2-t.2)).val+1 then 1/(((rank o (a.2-t.2)).val+1:ℕ):ℝ) else 0) ≤ _
    by_cases h2 : num ((flip hb o).symm (.inr ((φ t).symm f) : Slot g b u)) < (rank o (a.2-t.2)).val
    · rw [if_pos (by omega),if_pos h2]
      push_cast; exact le_rfl
    · rw [if_neg (by omega),if_neg h2]

/-- The harmonic sum. -/
def harm (b : ℕ) : ℝ := ∑ j : Fin b, 1/((j.val:ℝ)+1)

theorem sum_rank (k : Fin b) (o : Bool) (F : Fin b → ℝ) : ∑ s, F (rank o (k-s)) = ∑ j, F j := by
  rw [← Equiv.sum_comp ((Equiv.subLeft k).trans (rank o)) F]; rfl

theorem sum_shift (s : Fin b) (o : Bool) (F : Fin b → ℝ) : ∑ k, F (rank o (k-s)) = ∑ j, F j := by
  rw [← Equiv.sum_comp ((Equiv.subRight s).trans (rank o)) F]; rfl

omit [NeZero b] in
theorem sum_main (F : Main R g b → ℝ) :
    ∑ v, F v = ∑ t, ∑ o, F (t,o,none)+∑ t, ∑ o, ∑ h, F (t,o,some h) := by
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_prod_type,← sum_add_distrib]
  exact sum_congr rfl fun o _ => Fintype.sum_option _

theorem sum_base (a c : Fin g × Fin b) : ∑ t : Fin R × Fin b, ∑ o, pay hb φ a (t,o,none) (.inl c) =
    if c = a then 2*R*harm b else 0 := by
  simp only [pay_active]
  split
  · rw [Fintype.sum_prod_type]
    have h (r : Fin R) : ∑ s : Fin b, ∑ o, 1/((rank o (a.2-s)).val+1:ℝ) = 2*harm b := by
      rw [sum_comm]
      simp only [sum_rank a.2 _ fun j => 1/((j.val:ℝ)+1)]
      rw [sum_const]; simp [harm]
    rw [sum_congr rfl fun r _ => h r,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  · simp

theorem own_pay (a : Fin g × Fin b) : 2*R*harm b ≤ ∑ v, pay hb φ a v (.inl a) := by
  rw [sum_main,sum_base,if_pos rfl]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    pay_nonneg _ _ _ _ _)

theorem active_column (c : Fin g × Fin b) : ∑ a, ∑ v, pay hb φ a v (.inl c) ≤
    2*R*harm b+(g*b)*(2*(R*b)/u) := by
  have h (a : Fin g × Fin b) : ∑ v, pay hb φ a v (.inl c) ≤
      (if c = a then 2*R*harm b else 0)+2*(R*b)/u := by
    rw [sum_main,sum_base]
    refine add_le_add_right ?_ _
    calc _ ≤ ∑ _t : Fin R × Fin b, ∑ _o : Bool, 1/(u:ℝ) := by
          refine sum_le_sum fun t _ => sum_le_sum fun o _ => ?_
          refine (sum_le_sum fun h _ => pay_group hb φ a c t o h).trans (le_of_eq ?_)
          simp
      _ = _ := by simp [mul_div_assoc]; ring
  refine (sum_le_sum fun a _ => h a).trans (le_of_eq ?_)
  rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const]
  simp

theorem filler_column {C : ℕ → ℝ} (hC : ∀ (f : Fin u) (o : Bool) (j : Fin b),
    ((univ.filter fun t => num ((flip hb o).symm (.inr ((φ t).symm f) : Slot g b u)) < j.val).card:ℝ) ≤
      C j) (f : Fin u) :
    ∑ a : Fin g × Fin b, ∑ v, pay hb φ a v (.inr f) ≤ 2*g*∑ j : Fin b, C j/((j.val:ℝ)+1)+(g*b)*(2*(R*b)*g/u) := by
  have h1 : ∑ a : Fin g × Fin b, ∑ t, ∑ o, ∑ h, pay hb φ a (t,o,some h) (.inr f) ≤
      (g*b)*(2*(R*b)*g/u) := by
    refine (sum_le_sum fun a _ => sum_le_sum fun t _ => sum_le_sum fun o _ => sum_le_sum fun h _ =>
      pay_long hb φ a t o h _).trans (le_of_eq ?_)
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
    push_cast; ring
  have h2 : ∑ a : Fin g × Fin b, ∑ t, ∑ o, pay hb φ a (t,o,none) (.inr f) ≤
      2*g*∑ j : Fin b, C j/((j.val:ℝ)+1) := by
    let X (t : Fin R × Fin b) (o : Bool) : ℕ :=
      num ((flip hb o).symm (.inr ((φ t).symm f) : Slot g b u))
    let G (t : Fin R × Fin b) (o : Bool) (j : Fin b) : ℝ := if X t o < j.val then 1/((j.val:ℝ)+1) else 0
    calc _ ≤ ∑ a : Fin g × Fin b, ∑ t, ∑ o, G t o (rank o (a.2-t.2)) :=
          sum_le_sum fun a _ => sum_le_sum fun t _ => sum_le_sum fun o _ => pay_filler hb φ a f t o
      _ = ∑ t, ∑ o, (g:ℝ)*∑ j, G t o j := by
          rw [sum_comm]
          refine sum_congr rfl fun t _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun o _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [sum_shift t.2 o (G t o)]
          simp
      _ = (g:ℝ)*∑ o, ∑ j : Fin b, (1/((j.val:ℝ)+1))*(univ.filter fun t => X t o < j.val).card := by
          rw [sum_comm,mul_sum]
          refine sum_congr rfl fun o _ => ?_
          rw [← mul_sum,sum_comm]
          congr 1
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_filter,sum_const,nsmul_eq_mul]; ring
      _ ≤ (g:ℝ)*∑ _o : Bool, ∑ j : Fin b, (1/((j.val:ℝ)+1))*C j := by
          gcongr with o _ j _
          exact hC f o j
      _ = _ := by
          rw [sum_const]
          simp only [one_div_mul_eq_div]
          simp; ring
  simp only [sum_main]
  rw [sum_add_distrib]
  exact add_le_add h2 h1

#print axioms JointRanks.Size.own_pay
#print axioms JointRanks.Size.active_column
#print axioms JointRanks.Size.filler_column
end JointRanks.Size
