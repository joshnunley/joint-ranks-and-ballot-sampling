import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moving names into a random set of fixed size. A weight that ignores the
moved names changes by an explicit factor when these names pass from outside
the set to inside it. -/
noncomputable section
namespace JointRanks.Rare
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}

/-- Exchange one name with a member of the set outside Q. -/
theorem swap_one (Q : Finset X) (c : X) (g : Finset X → ℝ) (hg : ∀ A, 0 ≤ g A)
    (hinv : ∀ A, ∀ y ∈ A, y ∉ Q → c ∉ A → g (insert c (A.erase y)) = g A) {α β : ℝ}
    (hα : ∀ A : Finset X, A.card = K → c ∉ A → g A ≠ 0 → α ≤ (A \ Q).card)
    (hβ : ∀ A : Finset X, A.card = K → c ∈ A → g A ≠ 0 → ((univ \ A) \ Q).card ≤ β) :
    α * ∑ A ∈ powersetCard K univ with c ∉ A, g A ≤
      β * ∑ A ∈ powersetCard K univ with c ∈ A, g A := by
  have h1 : α * ∑ A ∈ powersetCard K univ with c ∉ A, g A ≤
      ∑ A ∈ powersetCard K univ with c ∉ A, ∑ _y ∈ A \ Q, g A := by
    rw [mul_sum]
    refine sum_le_sum fun A hA => ?_
    have hA := mem_filter.mp hA
    have hc : A.card = K := (mem_powersetCard.mp hA.1).2
    rw [sum_const,nsmul_eq_mul]
    by_cases h0 : g A = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hα A hc hA.2 h0) (hg A)
  have h2 : ∑ A ∈ powersetCard K univ with c ∈ A, ∑ _y ∈ (univ \ A) \ Q, g A ≤
      β * ∑ A ∈ powersetCard K univ with c ∈ A, g A := by
    rw [mul_sum]
    refine sum_le_sum fun A hA => ?_
    have hA := mem_filter.mp hA
    have hc : A.card = K := (mem_powersetCard.mp hA.1).2
    rw [sum_const,nsmul_eq_mul]
    by_cases h0 : g A = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_right (hβ A hc hA.2 h0) (hg A)
  refine h1.trans (le_trans (le_of_eq ?_) h2)
  rw [sum_sigma',sum_sigma']
  refine sum_nbij' (fun e => ⟨insert c (e.1.erase e.2),e.2⟩) (fun e => ⟨insert e.2 (e.1.erase c),e.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,y⟩ h
    simp only [mem_sigma,mem_filter,mem_powersetCard,subset_univ,true_and,mem_sdiff,mem_univ] at h ⊢
    obtain ⟨⟨hK,hc⟩,hy,hQ⟩ := h
    have hyc : y ≠ c := fun h => hc (h ▸ hy)
    refine ⟨⟨?_,mem_insert_self _ _⟩,?_,hQ⟩
    · rw [card_insert_of_notMem (fun h => hc (mem_of_mem_erase h)),card_erase_of_mem hy,hK]
      have := card_pos.mpr ⟨y,hy⟩
      omega
    · simp [hyc]
  · rintro ⟨A,y⟩ h
    simp only [mem_sigma,mem_filter,mem_powersetCard,subset_univ,true_and,mem_sdiff,mem_univ] at h ⊢
    obtain ⟨⟨hK,hc⟩,hy,hQ⟩ := h
    have hyc : c ≠ y := fun h => hy (h ▸ hc)
    refine ⟨⟨?_,by simp [hyc]⟩,mem_insert_self _ _,hQ⟩
    rw [card_insert_of_notMem (fun h => hy (mem_of_mem_erase h)),card_erase_of_mem hc,hK]
    have := card_pos.mpr ⟨c,hc⟩
    omega
  · rintro ⟨A,y⟩ h
    simp only [mem_sigma,mem_filter,mem_powersetCard,subset_univ,true_and,mem_sdiff] at h
    obtain ⟨⟨hK,hc⟩,hy,hQ⟩ := h
    have h1 : c ∉ A.erase y := fun h => hc (mem_of_mem_erase h)
    simp only [erase_insert h1,insert_erase hy]
  · rintro ⟨A,y⟩ h
    simp only [mem_sigma,mem_filter,mem_powersetCard,subset_univ,true_and,mem_sdiff,mem_univ] at h
    obtain ⟨⟨hK,hc⟩,hy,hQ⟩ := h
    have h1 : y ∉ A.erase c := fun h => hy (mem_of_mem_erase h)
    simp only [erase_insert h1,insert_erase hc]
  · rintro ⟨A,y⟩ h
    simp only [mem_sigma,mem_filter,mem_powersetCard,subset_univ,true_and,mem_sdiff] at h
    exact (hinv A y h.2.1 h.2.2 h.1.2).symm

/-- A weight is blind outside Q if exchanging names outside Q does not change it. -/
def Blind (Q : Finset X) (g : Finset X → ℝ) : Prop :=
  ∀ A c, c ∉ Q → ∀ y ∈ A, y ∉ Q → c ∉ A → g (insert c (A.erase y)) = g A

theorem swap_sets (C : Finset X) : ∀ (Q : Finset X) (g : Finset X → ℝ), (∀ A, 0 ≤ g A) →
    Blind Q g → Disjoint C Q →
    ((K - Q.card).descFactorial C.card : ℝ) *
      (∑ A ∈ powersetCard K univ with Disjoint C A, g A) ≤
    ((Fintype.card X - K).descFactorial C.card : ℝ) *
      ∑ A ∈ powersetCard K univ with C ⊆ A, g A := by
  induction C using Finset.induction_on with
  | empty => intro Q g hg _ _; simp
  | insert c C hc ih =>
    intro Q g hg hb hd
    have hcQ : c ∉ Q := disjoint_left.mp hd (mem_insert_self _ _)
    have hCQ : Disjoint C Q := disjoint_of_subset_left (subset_insert _ _) hd
    let g1 (A : Finset X) : ℝ := if Disjoint C A then g A else 0
    have h1 := swap_one (K:=K) (Q ∪ C) c g1 (fun A => by unfold g1; split; exacts [hg A,le_rfl])
      (fun A y hy hyQ hcA => by
        have hyQ' := notMem_union.mp hyQ
        have he : Disjoint C (insert c (A.erase y)) ↔ Disjoint C A := by
          simp only [disjoint_left]
          constructor
          · intro h x hx hA
            exact h hx (mem_insert_of_mem (mem_erase.mpr ⟨fun e => hyQ'.2 (e ▸ hx),hA⟩))
          · intro h x hx hA
            rcases mem_insert.mp hA with e | e
            · exact hc (e ▸ hx)
            · exact h hx (mem_of_mem_erase e)
        unfold g1
        simp only [he,hb A c hcQ y hy hyQ'.1 hcA])
      (α:=((K - Q.card : ℕ) : ℝ)) (β:=((Fintype.card X - K - C.card : ℕ) : ℝ))
      (fun A hA hcA hne => by
        have hdis : Disjoint C A := by by_contra h; exact hne (if_neg h)
        have : A \ (Q ∪ C) = A \ Q := by
          ext x; simp only [mem_sdiff,mem_union,not_or]
          exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun hx => disjoint_left.mp hdis hx h.1⟩⟩
        rw [this,← hA]
        exact_mod_cast le_card_sdiff Q A)
      (fun A hA hcA hne => by
        have hdis : Disjoint C A := by by_contra h; exact hne (if_neg h)
        have h2 : (univ \ A) \ (Q ∪ C) ⊆ (univ \ A) \ C := fun x hx => by
          simp only [mem_sdiff,mem_union,not_or] at hx ⊢; exact ⟨hx.1,hx.2.2⟩
        have h3 : ((univ \ A) \ C).card = Fintype.card X - K - C.card := by
          rw [card_sdiff_of_subset (fun x hx => mem_sdiff.mpr ⟨mem_univ x,
            fun h => disjoint_left.mp hdis hx h⟩),card_sdiff_of_subset (subset_univ _),hA,card_univ]
        exact_mod_cast (card_le_card h2).trans h3.le)
    let g2 (A : Finset X) : ℝ := if c ∈ A then g A else 0
    have h2 := ih (insert c Q) g2 (fun A => by unfold g2; split; exacts [hg A,le_rfl])
      (fun A d hd' y hy hyQ hdA => by
        have hd1 := fun h => hd' (mem_insert_of_mem h)
        have hy1 := fun h => hyQ (mem_insert_of_mem h)
        have hdc : c ≠ d := fun h => hd' (h ▸ mem_insert_self _ _)
        have hyc : c ≠ y := fun h => hyQ (h ▸ mem_insert_self _ _)
        have he : c ∈ insert d (A.erase y) ↔ c ∈ A := by simp [hdc,hyc]
        unfold g2
        simp only [he,hb A d hd1 y hy hy1 hdA])
      (disjoint_insert_right.mpr ⟨hc,hCQ⟩)
    have e1 : ∑ A ∈ powersetCard K univ with c ∉ A, g1 A =
        ∑ A ∈ powersetCard K univ with Disjoint (insert c C) A, g A := by
      unfold g1
      rw [← sum_filter,filter_filter]
      exact sum_congr (filter_congr fun A _ => by rw [disjoint_insert_left]) fun _ _ => rfl
    have e2 : ∑ A ∈ powersetCard K univ with c ∈ A, g1 A =
        ∑ A ∈ powersetCard K univ with Disjoint C A, g2 A := by
      unfold g1 g2
      rw [← sum_filter,filter_filter,← sum_filter,filter_filter]
      exact sum_congr (filter_congr fun A _ => and_comm) fun _ _ => rfl
    have e3 : ∑ A ∈ powersetCard K univ with C ⊆ A, g2 A =
        ∑ A ∈ powersetCard K univ with insert c C ⊆ A, g A := by
      unfold g2
      rw [← sum_filter,filter_filter]
      exact sum_congr (filter_congr fun A _ => by rw [insert_subset_iff]; exact and_comm)
        fun _ _ => rfl
    rw [e1,e2] at h1
    rw [e3] at h2
    rw [card_insert_of_notMem hc]
    have f1 : ((K - Q.card).descFactorial (C.card+1) : ℝ) =
        ((K - (insert c Q).card).descFactorial C.card : ℝ) * (K - Q.card : ℕ) := by
      rw [card_insert_of_notMem hcQ]
      rcases Nat.eq_zero_or_pos (K - Q.card) with h0 | h0
      · rw [h0]; simp
      · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [show K - (Q.card+1) = r by omega,hr,Nat.succ_descFactorial_succ]
        push_cast; ring
    have f2 : ((Fintype.card X - K).descFactorial (C.card+1) : ℝ) =
        ((Fintype.card X - K).descFactorial C.card : ℝ) * (Fintype.card X - K - C.card : ℕ) := by
      rw [Nat.descFactorial_succ]; push_cast; ring
    rw [f1,f2]
    calc _ = ((K - (insert c Q).card).descFactorial C.card : ℝ) * (((K - Q.card : ℕ) : ℝ) *
          ∑ A ∈ powersetCard K univ with Disjoint (insert c C) A, g A) := by ring
      _ ≤ ((K - (insert c Q).card).descFactorial C.card : ℝ) *
          (((Fintype.card X - K - C.card : ℕ) : ℝ) *
            ∑ A ∈ powersetCard K univ with Disjoint C A, g2 A) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((Fintype.card X - K - C.card : ℕ) : ℝ) * (((K - (insert c Q).card).descFactorial C.card : ℝ) *
            ∑ A ∈ powersetCard K univ with Disjoint C A, g2 A) := by ring
      _ ≤ ((Fintype.card X - K - C.card : ℕ) : ℝ) * (((Fintype.card X - K).descFactorial C.card : ℝ) *
            ∑ A ∈ powersetCard K univ with insert c C ⊆ A, g A) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = _ := by ring

theorem descFactorial_add_le (n a b : ℕ) :
    n.descFactorial (a+b) ≤ n.descFactorial a * n.descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc,Nat.descFactorial_succ,Nat.descFactorial_succ]
    calc (n-(a+b)) * n.descFactorial (a+b) ≤ (n-b) * (n.descFactorial a * n.descFactorial b) :=
          Nat.mul_le_mul (by omega) ih
      _ = _ := by ring

theorem descFactorial_sum_le {I : Type} (s : Finset I) (n : ℕ) (f : I → ℕ) :
    n.descFactorial (∑ i ∈ s, f i) ≤ ∏ i ∈ s, n.descFactorial (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    exact (descFactorial_add_le _ _ _).trans (Nat.mul_le_mul_left _ ih)

#print axioms JointRanks.Rare.swap_sets
#print axioms JointRanks.Rare.descFactorial_sum_le
end JointRanks.Rare
