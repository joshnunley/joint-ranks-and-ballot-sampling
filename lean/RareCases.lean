import RareDraws

/-! The comparison for several complete draws and for a single one. -/
noncomputable section
namespace JointRanks.Rare
open Finset
variable {L K h T : ℕ} {p : ℝ}

theorem compared_many (hp : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 < h) (hTK : T*h < K)
    (hbal : p*K ≤ h*(1-p)*(1-(h:ℝ)*(T*h : ℕ)/K)) :
    Compared L K h T p (1-((T*h:ℕ):ℝ)/K)⁻¹ := by
  intro N hN a hf
  exact rare_compare (R:=T*h) (u:=h) hp hp1 (Nat.cast_pos.mpr h0) hTK hbal N (fun j => (hN j).le)
    (by simp [hN]) a hf

/-- With one draw no condition on h² is needed. -/
theorem compared_one (hp : 0 ≤ p) (hp1 : p ≤ 1) (h0 : 0 < h) (hhK : h < K)
    (hbal : p*K ≤ h*(1-p)) : Compared L K h 1 p (1-(h:ℝ)/K)⁻¹ := by
  intro N hN a _
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hh : (0:ℝ) < h := Nat.cast_pos.mpr h0
  have hq : 0 ≤ 1-p := by linarith
  have hlt : (h:ℝ)/K < 1 := (div_lt_one hK).mpr (Nat.cast_lt.mpr hhK)
  have hκ : 1 ≤ (1-(h:ℝ)/K)⁻¹ := (one_le_inv₀ (by linarith)).mpr
    (by linarith [div_nonneg hh.le hK.le])
  simp only [Fin.prod_univ_one]
  set M := N 0
  have hM : M.card = h := hN 0
  by_cases ha : a ∈ M
  · let C := M.erase a
    have hC : C.card = h-1 := by rw [card_erase_of_mem ha,hM]
    let g (A : Finset (Fin L)) : ℝ := if a ∈ A then 1 else 0
    have hg (A) : 0 ≤ g A := by unfold g; split <;> norm_num
    have hb : Blind {a} g := by
      intro A c hc y hy hyQ hcA
      have hac : a ≠ c := fun e => hc (mem_singleton.mpr e.symm)
      have hay : a ≠ y := fun e => hyQ (mem_singleton.mpr e.symm)
      simp [g,hac,hay]
    have h1 := swap_sets (K:=K) C {a} g hg hb (disjoint_singleton_right.mpr (notMem_erase _ _))
    rw [card_singleton,hC] at h1
    have hf1 : 0 < falling (K-1) (h-1) := falling_pos (by omega)
    have hf2 : falling K h = K * falling (K-1) (h-1) := by
      have := falling_shift (K:=K) (s:=h-1) (by omega)
      have e : falling K h = falling K (h-1) * ((K:ℝ)-(h-1:ℕ)) := by
        have := Nat.descFactorial_succ K (h-1)
        rw [show h-1+1 = h by omega] at this
        unfold falling
        rw [this,Nat.cast_mul,Nat.cast_sub (by omega)]
        ring
      rw [e,this]
    have hG : 0 ≤ ∑ A ∈ powersetCard K univ with C ⊆ A, g A := sum_nonneg fun A _ => hg A
    have h2 : ∑ A ∈ powersetCard K univ with a ∈ A, seenRow p h K A a M =
        p/h/falling (L-K) (h-1) * ∑ A ∈ powersetCard K univ with Disjoint C A, g A := by
      rw [mul_sum,sum_filter,sum_filter]
      refine sum_congr rfl fun A _ => ?_
      by_cases haA : a ∈ A
      · have hd1 : ¬ Disjoint M A := fun e => disjoint_left.mp e ha haA
        simp only [haA,if_true,seenRow,ha,not_true,and_false,if_false,hd1,true_and,zero_add,hM,
          Fintype.card_fin,g,mul_one,C]
      · simp [haA,g]
    have h3 : ∑ A ∈ powersetCard K univ with a ∈ A, plainRow p K A M =
        (1-p)/falling K h * ∑ A ∈ powersetCard K univ with C ⊆ A, g A := by
      rw [mul_sum,sum_filter,sum_filter]
      refine sum_congr rfl fun A _ => ?_
      by_cases haA : a ∈ A
      · have hd1 : ¬ Disjoint M A := fun e => disjoint_left.mp e ha haA
        have hs : M ⊆ A ↔ C ⊆ A := by
          rw [← insert_erase ha,insert_subset_iff]; simp [haA,C]
        simp only [haA,if_true,plainRow,hd1,if_false,add_zero,hs,hM,g,mul_one]
      · simp [haA,g]
    rw [h2,h3]
    have hfin : p/h/falling (L-K) (h-1) * ∑ A ∈ powersetCard K univ with Disjoint C A, g A ≤
        (1-p)/falling K h * ∑ A ∈ powersetCard K univ with C ⊆ A, g A := by
      rw [Fintype.card_fin] at h1
      change falling (K-1) (h-1) * _ ≤ falling (L-K) (h-1) * _ at h1
      have h4 : ∑ A ∈ powersetCard K univ with Disjoint C A, g A ≤
          falling (L-K) (h-1)/falling (K-1) (h-1) *
            ∑ A ∈ powersetCard K univ with C ⊆ A, g A := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hf1,mul_comm]; exact h1
      refine (mul_le_mul_of_nonneg_left h4 (div_nonneg (by positivity)
        (falling_nonneg _ _))).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hG
      have h5 : p/h ≤ (1-p)/K := by rw [div_le_div_iff₀ hh hK]; linarith
      calc p/h/falling (L-K) (h-1) * (falling (L-K) (h-1)/falling (K-1) (h-1)) ≤
            p/h/falling (K-1) (h-1) := by
            by_cases h0 : falling (L-K) (h-1) = 0
            · rw [h0]; simp; positivity
            · exact le_of_eq (by field_simp)
        _ ≤ (1-p)/K/falling (K-1) (h-1) := div_le_div_of_nonneg_right h5 hf1.le
        _ = _ := by rw [hf2,div_div]
    refine hfin.trans (le_mul_of_one_le_left (mul_nonneg ?_ hG) hκ)
    exact div_nonneg hq (falling_nonneg _ _)
  · rw [mul_sum]
    refine sum_le_sum fun A _ => ?_
    have := ordinary_row (K:=K) (h:=h) (A:=A) hp hp1 ha (by omega)
    rwa [hM] at this

#print axioms JointRanks.Rare.compared_many
#print axioms JointRanks.Rare.compared_one
end JointRanks.Rare
