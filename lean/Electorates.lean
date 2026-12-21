import TableRule

/-! Electorates need not have the same support or number of voters.
Pad their probability vectors by zeros on the disjoint union. -/
noncomputable section
namespace JointRanks
open Finset
variable {m d : ℕ} [NeZero m] {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']
    (b : Ω → Equiv.Perm (Fin m)) (p : Ω → ℝ)
    (b' : Ω' → Equiv.Perm (Fin m)) (q : Ω' → ℝ)

open Classical in
def commonData (d : ℕ) : Prop :=
  ∀ S : Finset (Fin m), S.card = d → ∀ u : Fin m → Fin m,
    (∑ ω, if ∀ c ∈ S, (b ω).symm c = u c then p ω else 0) =
    (∑ ω, if ∀ c ∈ S, (b' ω).symm c = u c then q ω else 0)

omit [NeZero m] in
theorem padded_tables (h : commonData b p b' q d) :
    exactTables (Sum.elim b b') (Sum.elim p 0) (Sum.elim 0 q) d := by
  intro S hS u
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  conv_lhs =>
    rhs
    rw [sum_eq_zero (by intro i _; split <;> rfl)]
  conv_rhs =>
    lhs
    rw [sum_eq_zero (by intro i _; split <;> rfl)]
  rw [add_zero,zero_add]
  refine Eq.trans ?_ (Eq.trans (h S hS u) ?_)
  · apply sum_congr rfl
    intro ω _
    by_cases he : ∀ c ∈ S, (b ω).symm c = u c
    · exact (if_pos he).trans (if_pos he).symm
    · exact (if_neg he).trans (if_neg he).symm
  · apply sum_congr rfl
    intro ω _
    by_cases he : ∀ c ∈ S, (b' ω).symm c = u c
    · exact (if_pos he).trans (if_pos he).symm
    · exact (if_neg he).trans (if_neg he).symm

theorem same_rule (hd : 0 < d) (hm : d ≤ m) (h : commonData b p b' q d) :
    tableRule b p d = tableRule b' q d := by
  have hr := (schedule hd hm).1
  apply matching_decisions
  intro l
  apply matching_gains
  intro y
  have he := bill_visible (r:=initial m d) (D:=d-initial m d)
    (n:=cutoff m-initial m d) y _ _ _ (by omega) (by omega) (by simpa using hm)
    (padded_tables b p b' q h)
  funext i
  simpa only [avg,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    zero_mul,sum_const_zero,add_zero,zero_add] using congrFun he i

#print axioms padded_tables
#print axioms same_rule
end JointRanks
