import SwapSets
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Moving a prescribed part of a group into the random set. The factor depends
on the room that the set has outside the names already used. The number of
moved names is at most twice its mean half of the time. -/
noncomputable section
namespace JointRanks.Rare
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] {K : ℕ}

theorem swap_room (C : Finset X) : ∀ (Q : Finset X) (g : Finset X → ℝ) (k : ℕ), (∀ A, 0 ≤ g A) →
    Blind Q g → Disjoint C Q → (∀ A : Finset X, A.card = K → g A ≠ 0 → k ≤ (A \ Q).card) →
    (k.descFactorial C.card : ℝ) *
      (∑ A ∈ powersetCard K univ with Disjoint C A, g A) ≤
    ((Fintype.card X - K).descFactorial C.card : ℝ) *
      ∑ A ∈ powersetCard K univ with C ⊆ A, g A := by
  induction C using Finset.induction_on with
  | empty => intro Q g k hg _ _ _; simp
  | insert c C hc ih =>
    intro Q g k hg hb hd hk
    have hG : 0 ≤ ∑ A ∈ powersetCard K univ with insert c C ⊆ A, g A := sum_nonneg fun A _ => hg A
    rw [card_insert_of_notMem hc]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      rw [Nat.zero_descFactorial_succ,Nat.cast_zero,zero_mul]
      exact mul_nonneg (Nat.cast_nonneg _) hG
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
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
      (α:=((k+1 : ℕ) : ℝ)) (β:=((Fintype.card X - K - C.card : ℕ) : ℝ))
      (fun A hA hcA hne => by
        have hdis : Disjoint C A := by by_contra h; exact hne (if_neg h)
        have : A \ (Q ∪ C) = A \ Q := by
          ext x; simp only [mem_sdiff,mem_union,not_or]
          exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun hx => disjoint_left.mp hdis hx h.1⟩⟩
        rw [this]
        exact_mod_cast hk A hA fun e => hne (by unfold g1; rw [if_pos hdis,e]))
      (fun A hA hcA hne => by
        have hdis : Disjoint C A := by by_contra h; exact hne (if_neg h)
        have h2 : (univ \ A) \ (Q ∪ C) ⊆ (univ \ A) \ C := fun x hx => by
          simp only [mem_sdiff,mem_union,not_or] at hx ⊢; exact ⟨hx.1,hx.2.2⟩
        have h3 : ((univ \ A) \ C).card = Fintype.card X - K - C.card := by
          rw [card_sdiff_of_subset (fun x hx => mem_sdiff.mpr ⟨mem_univ x,
            fun h => disjoint_left.mp hdis hx h⟩),card_sdiff_of_subset (subset_univ _),hA,card_univ]
        exact_mod_cast (card_le_card h2).trans h3.le)
    let g2 (A : Finset X) : ℝ := if c ∈ A then g A else 0
    have h2 := ih (insert c Q) g2 k (fun A => by unfold g2; split; exacts [hg A,le_rfl])
      (fun A d hd' y hy hyQ hdA => by
        have hd1 := fun h => hd' (mem_insert_of_mem h)
        have hy1 := fun h => hyQ (mem_insert_of_mem h)
        have hdc : c ≠ d := fun h => hd' (h ▸ mem_insert_self _ _)
        have hyc : c ≠ y := fun h => hyQ (h ▸ mem_insert_self _ _)
        have he : c ∈ insert d (A.erase y) ↔ c ∈ A := by simp [hdc,hyc]
        unfold g2
        simp only [he,hb A d hd1 y hy hy1 hdA])
      (disjoint_insert_right.mpr ⟨hc,hCQ⟩)
      (fun A hA hne => by
        have hcA : c ∈ A := by by_contra h; exact hne (if_neg h)
        have h3 := hk A hA fun e => hne (by unfold g2; rw [if_pos hcA,e])
        rw [sdiff_insert,card_erase_of_mem (mem_sdiff.mpr ⟨hcA,hcQ⟩)]
        omega)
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
    have f1 : ((k+1).descFactorial (C.card+1) : ℝ) =
        (k.descFactorial C.card : ℝ) * ((k+1:ℕ):ℝ) := by
      rw [Nat.succ_descFactorial_succ]; push_cast; ring
    have f2 : ((Fintype.card X - K).descFactorial (C.card+1) : ℝ) =
        ((Fintype.card X - K).descFactorial C.card : ℝ) * (Fintype.card X - K - C.card : ℕ) := by
      rw [Nat.descFactorial_succ]; push_cast; ring
    rw [Nat.succ_eq_add_one,f1,f2]
    calc _ = (k.descFactorial C.card : ℝ) * (((k+1 : ℕ) : ℝ) *
          ∑ A ∈ powersetCard K univ with Disjoint (insert c C) A, g A) := by ring
      _ ≤ (k.descFactorial C.card : ℝ) *
          (((Fintype.card X - K - C.card : ℕ) : ℝ) *
            ∑ A ∈ powersetCard K univ with Disjoint C A, g2 A) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = ((Fintype.card X - K - C.card : ℕ) : ℝ) * ((k.descFactorial C.card : ℝ) *
            ∑ A ∈ powersetCard K univ with Disjoint C A, g2 A) := by ring
      _ ≤ ((Fintype.card X - K - C.card : ℕ) : ℝ) * (((Fintype.card X - K).descFactorial C.card : ℝ) *
            ∑ A ∈ powersetCard K univ with insert c C ⊆ A, g A) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = _ := by ring

/-- Move exactly the names in D. -/
theorem swap_part {C D Q : Finset X} (hD : D ⊆ C) {g : Finset X → ℝ} {k : ℕ} (hg : ∀ A, 0 ≤ g A)
    (hb : Blind Q g) (hd : Disjoint C Q)
    (hk : ∀ A : Finset X, A.card = K → g A ≠ 0 → k ≤ (A \ Q).card) :
    (k.descFactorial D.card : ℝ) *
      (∑ A ∈ powersetCard K univ with Disjoint C A, g A) ≤
    ((Fintype.card X - K).descFactorial D.card : ℝ) *
      ∑ A ∈ powersetCard K univ with A ∩ C = D, g A := by
  let g1 (A : Finset X) : ℝ := if Disjoint (C \ D) A then g A else 0
  have h1 := swap_room (K:=K) D (Q ∪ (C \ D)) g1 k
    (fun A => by unfold g1; split; exacts [hg A,le_rfl])
    (fun A c hc y hy hyQ hcA => by
      obtain ⟨hc1,hc2⟩ := notMem_union.mp hc
      obtain ⟨hy1,hy2⟩ := notMem_union.mp hyQ
      have he : Disjoint (C \ D) (insert c (A.erase y)) ↔ Disjoint (C \ D) A := by
        simp only [disjoint_left]
        constructor
        · intro h x hx hA
          exact h hx (mem_insert_of_mem (mem_erase.mpr ⟨fun e => hy2 (e ▸ hx),hA⟩))
        · intro h x hx hA
          rcases mem_insert.mp hA with e | e
          · exact hc2 (e ▸ hx)
          · exact h hx (mem_of_mem_erase e)
      unfold g1
      simp only [he,hb A c hc1 y hy hy1 hcA])
    (disjoint_union_right.mpr ⟨disjoint_of_subset_left hD hd,disjoint_sdiff⟩)
    (fun A hA hne => by
      have hdis : Disjoint (C \ D) A := by by_contra h; exact hne (if_neg h)
      have h2 : A \ (Q ∪ (C \ D)) = A \ Q := by
        ext x; simp only [mem_sdiff,mem_union,not_or]
        exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun hx =>
          disjoint_left.mp hdis (mem_sdiff.mpr hx) h.1⟩⟩
      rw [h2]
      exact hk A hA fun e => hne (by unfold g1; rw [if_pos hdis,e]))
  have e1 : ∑ A ∈ powersetCard K univ with Disjoint D A, g1 A =
      ∑ A ∈ powersetCard K univ with Disjoint C A, g A := by
    unfold g1
    rw [← sum_filter,filter_filter]
    refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
    rw [← disjoint_union_left,union_sdiff_of_subset hD]
  have e2 : ∑ A ∈ powersetCard K univ with D ⊆ A, g1 A =
      ∑ A ∈ powersetCard K univ with A ∩ C = D, g A := by
    unfold g1
    rw [← sum_filter,filter_filter]
    refine sum_congr (filter_congr fun A _ => ?_) fun _ _ => rfl
    constructor
    · rintro ⟨h1,h2⟩
      ext x
      simp only [mem_inter]
      refine ⟨fun h => ?_,fun h => ⟨h1 h,hD h⟩⟩
      by_contra hx
      exact disjoint_left.mp h2 (mem_sdiff.mpr ⟨h.2,hx⟩) h.1
    · intro h
      refine ⟨fun x hx => (mem_inter.mp (h ▸ hx)).1,disjoint_left.mpr fun x hx hA => ?_⟩
      exact (mem_sdiff.mp hx).2 (h ▸ mem_inter.mpr ⟨hA,(mem_sdiff.mp hx).1⟩)
  rwa [e1,e2] at h1

omit [Fintype X] in
theorem subset_mean (C : Finset X) (ρ : ℝ) :
    ∑ D ∈ C.powerset, (D.card:ℝ)*(ρ^D.card*(1-ρ)^(C.card-D.card)) = C.card*ρ := by
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C hc ih =>
    have ht := sum_pow_mul_eq_add_pow ρ (1-ρ) C
    rw [add_sub_cancel,one_pow] at ht
    rw [sum_powerset_insert hc,card_insert_of_notMem hc]
    have h1 : ∑ D ∈ C.powerset, (D.card:ℝ)*(ρ^D.card*(1-ρ)^(C.card+1-D.card)) =
        (1-ρ)*∑ D ∈ C.powerset, (D.card:ℝ)*(ρ^D.card*(1-ρ)^(C.card-D.card)) := by
      rw [mul_sum]
      refine sum_congr rfl fun D hD => ?_
      rw [Nat.succ_sub (card_le_card (mem_powerset.mp hD)),pow_succ]; ring
    have h2 : ∑ D ∈ C.powerset, ((insert c D).card:ℝ)*(ρ^(insert c D).card*
        (1-ρ)^(C.card+1-(insert c D).card)) =
        ρ*∑ D ∈ C.powerset, (D.card:ℝ)*(ρ^D.card*(1-ρ)^(C.card-D.card)) +
        ρ*∑ D ∈ C.powerset, ρ^D.card*(1-ρ)^(C.card-D.card) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun D hD => ?_
      rw [card_insert_of_notMem fun e => hc (mem_powerset.mp hD e),Nat.add_sub_add_right,pow_succ]
      push_cast; ring
    rw [h1,h2,ih,ht]; push_cast; ring

omit [Fintype X] in
/-- At least half of the weight has at most twice the mean number of names. -/
theorem subset_half (C : Finset X) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {y : ℕ}
    (hy : 2*(C.card*ρ) ≤ y+1) :
    1/2 ≤ ∑ D ∈ C.powerset with D.card ≤ y, ρ^D.card*(1-ρ)^(C.card-D.card) := by
  have ht := sum_pow_mul_eq_add_pow ρ (1-ρ) C
  rw [add_sub_cancel,one_pow,← sum_filter_add_sum_filter_not _ (fun D => D.card ≤ y)] at ht
  have hw (D : Finset X) : 0 ≤ ρ^D.card*(1-ρ)^(C.card-D.card) :=
    mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
  have h2 : ((y:ℝ)+1) * ∑ D ∈ C.powerset with ¬ D.card ≤ y, ρ^D.card*(1-ρ)^(C.card-D.card) ≤
      C.card*ρ := by
    rw [← subset_mean C ρ,mul_sum]
    refine (sum_le_sum fun D hD => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun D _ _ => mul_nonneg (Nat.cast_nonneg _) (hw D))
    refine mul_le_mul_of_nonneg_right ?_ (hw D)
    have := (mem_filter.mp hD).2
    exact_mod_cast (by omega : y+1 ≤ D.card)
  have hy0 : (0:ℝ) < y+1 := by positivity
  set s := ∑ D ∈ C.powerset with ¬ D.card ≤ y, ρ^D.card*(1-ρ)^(C.card-D.card)
  have h3 : ((y:ℝ)+1)*(2*s) ≤ ((y:ℝ)+1)*1 := by linarith
  have h4 := le_of_mul_le_mul_left h3 hy0
  linarith

#print axioms JointRanks.Rare.swap_part
#print axioms JointRanks.Rare.subset_half
end JointRanks.Rare
