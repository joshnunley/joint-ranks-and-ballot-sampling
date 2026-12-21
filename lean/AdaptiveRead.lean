import Marginal

/-! Adaptive and interleaved reads. Fix all random choices of the
algorithm. A leaf carries a real payoff, such as a winner indicator.
Draws are independent samples from a common ballot law. -/
noncomputable section
open Finset
namespace JointRanks
section
open Classical
variable {D R C Ω : Type*} [DecidableEq D]

inductive Plan (D R C : Type*) where
  | stop (pay : ℝ)
  | ask (j : D) (r : R) (next : C → Plan D R C)

abbrev History (D R C : Type*) := D → Finset (R × C)

def record (S : History D R C) (j : D) (r : R) (c : C) :=
  Function.update S j (insert (r,c) (S j))

def Plan.legal (d : ℕ) : Plan D R C → History D R C → Prop
  | .stop _, S => ∀ j, (S j).card ≤ d
  | .ask j r t, S => ∀ c, (t c).legal d (record S j r c)

variable (b : Ω → R ≃ C)

def Plan.run (x : D → Ω) : Plan D R C → ℝ
  | .stop v => v
  | .ask j r t => Plan.run x (t (b (x j) r))

def event (S : History D R C) (x : D → Ω) : Prop :=
  ∀ j, ∀ e ∈ S j, b (x j) e.1 = e.2

theorem record_event (S : History D R C) (x : D → Ω) (j : D) (r : R) (c : C) :
    event b (record S j r c) x ↔ event b S x ∧ b (x j) r = c := by
  have h (l : D) (hl : l ≠ j) : record S j r c l = S l := Function.update_of_ne hl _ _
  have he : record S j r c j = insert (r,c) (S j) := Function.update_self _ _ _
  constructor
  · intro ok
    refine ⟨fun l e ha => ok l e ?_,ok j (r,c) (by rw [he]; exact mem_insert_self _ _)⟩
    by_cases hl : l = j
    · subst l; rw [he]; exact mem_insert_of_mem ha
    · rwa [h l hl]
  · rintro ⟨ok,hc⟩ l e ha
    by_cases hl : l = j
    · subst l
      rw [he,mem_insert] at ha
      rcases ha with rfl|ht
      · exact hc
      · exact ok _ _ ht
    rw [h l hl] at ha
    exact ok _ _ ha

variable [Fintype D] [Fintype Ω] (p q : Ω → ℝ)

def payoff (S : History D R C) (t : Plan D R C) : ℝ :=
  ∑ x : D → Ω, if event b S x then (∏ j, p (x j)) * t.run b x else 0

theorem mass_factor (S : History D R C) (v : ℝ) :
    payoff b p S (.stop v) =
      (∏ j, ∑ ω, if ∀ e ∈ S j, b ω e.1 = e.2 then p ω else 0) * v := by
  rw [payoff,Fintype.prod_sum (κ:=fun _ : D => Ω),sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases h : event b S x
  · rw [if_pos h,Plan.run]
    refine congrArg (· * v) (prod_congr rfl fun i _ => ?_)
    rw [if_pos (h i)]
  · rw [if_neg h]
    unfold event at h
    push Not at h
    obtain ⟨j,e,he,hne⟩ := h
    symm
    apply mul_eq_zero_of_left
    apply prod_eq_zero (mem_univ j)
    exact if_neg (fun ha => hne (ha e he))

variable [Fintype C]

theorem split_payoff (S : History D R C) (j : D) (r : R) (t : C → Plan D R C) :
    payoff b p S (.ask j r t) =
      ∑ c, payoff b p (record S j r c) (t c) := by
  unfold payoff
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : event b S x
  · simp only [record_event,h,true_and,if_true,Plan.run]
    rw [Fintype.sum_ite_eq]
  · simp [record_event,h]

theorem adapt [Fintype R] {d : ℕ} (hd : d ≤ Fintype.card C)
    (ht : exactTables b p q d) (t : Plan D R C) (S : History D R C) (h : t.legal d S) :
    payoff b p S t = payoff b q S t := by
  induction t generalizing S with
  | stop v =>
    rw [mass_factor,mass_factor]
    refine congrArg (· * v) (prod_congr rfl fun j _ => ?_)
    have hj : (S j).card ≤ d := h j
    have e := tuple_mass b p q (marginal b p q hd ht)
      (I:=↥(S j)) (by simpa using hj) (fun x => x.val.1) (fun x => x.val.2)
    simpa only [funext_iff,Function.comp_apply,Subtype.forall] using e
  | ask j r next ih =>
    rw [split_payoff,split_payoff]
    exact sum_congr rfl fun c _ => ih c _ (h c)

theorem interleaved [Fintype R] {d : ℕ} (hd : d ≤ Fintype.card C)
    (ht : exactTables b p q d) (t : Plan D R C) (h : t.legal d (fun _ => ∅)) :
    (∑ x : D → Ω, (∏ j, p (x j)) * t.run b x) =
    ∑ x : D → Ω, (∏ j, q (x j)) * t.run b x := by
  simpa [payoff,event] using adapt b p q hd ht t _ h

end
#print axioms record_event
#print axioms mass_factor
#print axioms split_payoff
#print axioms interleaved
end JointRanks
