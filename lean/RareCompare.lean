import SwapSets
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Ring.Pow

/-! Comparison of the experiment with a distinguished name and the reference
experiment, for fixed lists of names seen on each draw. The set A is hidden.
`seenRow` is the chance factor of a list when the name a is distinguished,
`plainRow` the factor in the reference experiment. If no companion of a is seen
twice, the first total is at most a constant near one times the second. -/
noncomputable section
namespace JointRanks.Rare
open Finset
variable {X : Type} [Fintype X] [DecidableEq X] {T K : ℕ} {p h : ℝ}

def falling (n k : ℕ) : ℝ := n.descFactorial k

theorem falling_nonneg (n k : ℕ) : 0 ≤ falling n k := Nat.cast_nonneg _

theorem falling_pos {n k : ℕ} (h : k ≤ n) : 0 < falling n k :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 => by
    rw [Nat.descFactorial_eq_zero_iff_lt] at h0; omega)

def seenRow (p h : ℝ) (K : ℕ) (A : Finset X) (a : X) (N : Finset X) : ℝ :=
  (if N ⊆ A ∧ a ∉ N then (1-p)/falling (K-1) N.card else 0) +
  (if Disjoint N A then p/falling (Fintype.card X - K) N.card else 0) +
  if a ∈ N ∧ Disjoint (N.erase a) A then p/h/falling (Fintype.card X - K) (N.card-1) else 0

def plainRow (p : ℝ) (K : ℕ) (A : Finset X) (N : Finset X) : ℝ :=
  (if N ⊆ A then (1-p)/falling K N.card else 0) +
  if Disjoint N A then p/falling (Fintype.card X - K) N.card else 0

theorem plainRow_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (A N : Finset X) : 0 ≤ plainRow p K A N := by
  unfold plainRow
  have := falling_nonneg K N.card
  have := falling_nonneg (Fintype.card X - K) N.card
  have : 0 ≤ 1-p := by linarith
  refine add_nonneg ?_ ?_ <;> split <;> positivity

theorem seenRow_nonneg (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 ≤ h) (A N : Finset X) (a : X) :
    0 ≤ seenRow p h K A a N := by
  unfold seenRow
  have := falling_nonneg (K-1) N.card
  have := falling_nonneg (Fintype.card X - K) N.card
  have := falling_nonneg (Fintype.card X - K) (N.card-1)
  have : 0 ≤ 1-p := by linarith
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split <;> positivity

theorem falling_shift {s : ℕ} (hs : s < K) :
    falling K s * ((K:ℝ)-s) = K * falling (K-1) s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show K ≠ 0 by omega)
  have h1 := Nat.succ_descFactorial_succ k s
  have h2 := Nat.descFactorial_succ (k+1) s
  have h3 : ((k+1-s : ℕ):ℝ) = ((k+1 : ℕ):ℝ) - s := by rw [Nat.cast_sub (by omega)]
  unfold falling
  rw [show k+1-1 = k by omega,← h3]
  have := h2.symm.trans h1
  rw [mul_comm]
  exact_mod_cast this

/-- A row without a changes only by the factor K/(K-s). -/
theorem ordinary_row (hp : 0 ≤ p) (_hp1 : p ≤ 1) {A N : Finset X} {a : X} (ha : a ∉ N)
    (hN : N.card < K) :
    seenRow p h K A a N ≤ (1 - (N.card:ℝ)/K)⁻¹ * plainRow p K A N := by
  have hK : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hs : (N.card:ℝ) < K := by exact_mod_cast hN
  have hd : 0 < (K:ℝ) - N.card := by linarith
  have hx : (1 - (N.card:ℝ)/K)⁻¹ = K/(K-N.card) := by field_simp
  have h1 : (1:ℝ) ≤ K/(K-N.card) := by
    rw [le_div_iff₀ hd]; linarith [(Nat.cast_nonneg N.card : (0:ℝ) ≤ N.card)]
  have hf := falling_shift hN
  have hf1 : 0 < falling (K-1) N.card := falling_pos (by omega)
  have hf2 : 0 < falling K N.card := falling_pos hN.le
  rw [hx]
  unfold seenRow plainRow
  simp only [ha,not_false_iff,and_true,false_and,if_false,add_zero]
  rw [mul_add]
  refine add_le_add (le_of_eq ?_) ?_
  · split
    · rw [div_mul_div_comm,div_eq_div_iff hf1.ne' (by positivity)]
      linear_combination (1-p) * hf
    · simp
  · split
    · exact le_mul_of_one_le_left (div_nonneg hp (falling_nonneg _ _)) h1
    · simp

theorem inverse_prod {I : Type} (s : Finset I) (f : I → ℝ) (h0 : ∀ i ∈ s, 0 ≤ f i)
    (h1 : ∑ i ∈ s, f i < 1) :
    (∏ i ∈ s, (1 - f i)⁻¹) ≤ (1 - ∑ i ∈ s, f i)⁻¹ := by
  classical
  have key : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
    have h1' : ∀ s' ⊆ s, ∑ i ∈ s', f i ≤ 1 → 1 - ∑ i ∈ s', f i ≤ ∏ i ∈ s', (1 - f i) := by
      intro s'
      induction s' using Finset.induction_on with
      | empty => simp
      | insert i t hi ih =>
        intro hs hle
        rw [sum_insert hi] at hle ⊢
        rw [prod_insert hi]
        have hi0 := h0 i (hs (mem_insert_self _ _))
        have ht0 : 0 ≤ ∑ j ∈ t, f j := sum_nonneg fun j hj => h0 j (hs (mem_insert_of_mem hj))
        have := ih ((subset_insert _ _).trans hs) (by linarith)
        have h3 : 0 ≤ 1 - f i := by linarith
        nlinarith [mul_le_mul_of_nonneg_left this h3]
    exact h1' s subset_rfl h1.le
  rw [prod_inv_distrib]
  exact inv_anti₀ (by linarith) key

/-- No companion of a is seen on another draw. -/
def Fresh (N : Fin T → Finset X) (a : X) : Prop :=
  ∀ j, a ∈ N j → ∀ i, i ≠ j → Disjoint ((N j).erase a) (N i)

theorem blind_row {N : Finset X} {Q : Finset X} (hN : N ⊆ Q) : Blind Q (plainRow p K · N) := by
  intro A c hc y hy hyQ hcA
  have h1 : N ⊆ insert c (A.erase y) ↔ N ⊆ A := by
    constructor
    · intro h x hx
      rcases mem_insert.mp (h hx) with e | e
      · exact absurd (hN hx) (e ▸ hc)
      · exact mem_of_mem_erase e
    · intro h x hx
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun e => hyQ (e ▸ hN hx),h hx⟩)
  have h2 : Disjoint N (insert c (A.erase y)) ↔ Disjoint N A := by
    simp only [disjoint_left]
    constructor
    · intro h x hx hA
      exact h hx (mem_insert_of_mem (mem_erase.mpr ⟨fun e => hyQ (e ▸ hN hx),hA⟩))
    · intro h x hx hA
      rcases mem_insert.mp hA with e | e
      · exact hc (e ▸ hN hx)
      · exact h hx (mem_of_mem_erase e)
  simp only [plainRow,h1,h2]

theorem rare_compare {R u : ℕ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : 0 < h)
    (hRK : R < K) (hbal : p * K ≤ h * (1-p) * (1 - (u:ℝ)*R/K))
    (N : Fin T → Finset X) (hu : ∀ j, (N j).card ≤ u) (hR : ∑ j, (N j).card ≤ R)
    (a : X) (hf : Fresh N a) :
    ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, seenRow p h K A a (N j) ≤
      (1 - (R:ℝ)/K)⁻¹ * ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, plainRow p K A (N j) := by
  classical
  have hK : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hRK' : (R:ℝ) < K := by exact_mod_cast hRK
  have hN (j) : (N j).card ≤ R := (single_le_sum (f:=fun j => (N j).card)
    (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hR
  let V : Finset (Fin T) := univ.filter fun j => a ∈ N j
  let W : Finset (Fin T) := univ.filter fun j => a ∉ N j
  have split (f : Fin T → ℝ) : ∏ j, f j = (∏ j ∈ V, f j) * ∏ j ∈ W, f j :=
    (prod_filter_mul_prod_filter_not univ (fun j => a ∈ N j) f).symm
  let C : Finset X := V.biUnion fun j => (N j).erase a
  let Q : Finset X := insert a (W.biUnion N)
  have hCQ : Disjoint C Q := by
    rw [disjoint_left]
    intro x hx hQ
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp hQ with e | e
    · exact (mem_erase.mp hx).1 e
    · obtain ⟨i,hi,hxi⟩ := mem_biUnion.mp e
      have haj := (mem_filter.mp hj).2
      have hij : i ≠ j := fun e => (mem_filter.mp hi).2 (e ▸ haj)
      exact disjoint_left.mp (hf j haj i hij) hx hxi
  have hCc : C.card = ∑ j ∈ V, ((N j).card - 1) := by
    rw [card_biUnion]
    · exact sum_congr rfl fun j hj => card_erase_of_mem (mem_filter.mp hj).2
    · intro j hj i hi hij
      exact disjoint_of_subset_right (erase_subset _ _) (hf j (mem_filter.mp hj).2 i hij.symm)
  have hcount : C.card = 0 ∨ Q.card + C.card ≤ R := by
    rcases V.eq_empty_or_nonempty with hV | hV
    · left; rw [hCc,hV,sum_empty]
    right
    have h1 : Q.card ≤ 1 + ∑ j ∈ W, (N j).card :=
      (card_insert_le _ _).trans (by rw [add_comm]; exact Nat.add_le_add_left card_biUnion_le _)
    have h2 : ∑ j ∈ V, ((N j).card - 1) + V.card = ∑ j ∈ V, (N j).card := by
      rw [card_eq_sum_ones,← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have := card_pos.mpr ⟨a,(mem_filter.mp hj).2⟩
      omega
    have h3 : ∑ j ∈ V, (N j).card + ∑ j ∈ W, (N j).card = ∑ j, (N j).card :=
      sum_filter_add_sum_filter_not univ (fun j => a ∈ N j) _
    have := card_pos.mpr hV
    omega
  let g (A : Finset X) : ℝ := if a ∈ A then ∏ j ∈ W, plainRow p K A (N j) else 0
  have hg (A) : 0 ≤ g A := by
    unfold g; split
    · exact prod_nonneg fun j _ => plainRow_nonneg hp hp1 A _
    · exact le_rfl
  have hblind : Blind Q g := by
    intro A c hc y hy hyQ hcA
    have hac : a ≠ c := fun e => hc (e ▸ mem_insert_self _ _)
    have hay : a ≠ y := fun e => hyQ (e ▸ mem_insert_self _ _)
    have h1 : a ∈ insert c (A.erase y) ↔ a ∈ A := by simp [hac,hay]
    unfold g
    simp only [h1]
    split
    · refine prod_congr rfl fun j hj => ?_
      exact blind_row (Q:=Q) (fun x hx => mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,hx⟩))
        A c hc y hy hyQ hcA
    · rfl
  have hswap := swap_sets (K:=K) C Q g hg hblind hCQ
  set n := Fintype.card X - K
  let α : ℝ := ∏ j ∈ V, p/h/falling n ((N j).card-1)
  let ω : ℝ := ∏ j ∈ W, (1 - ((N j).card:ℝ)/K)⁻¹
  let β : ℝ := ∏ j ∈ V, (1-p)/falling K (N j).card
  have hα : 0 ≤ α := prod_nonneg fun j _ => div_nonneg (by positivity) (falling_nonneg _ _)
  have hlt (j) : ((N j).card:ℝ)/K < 1 := by
    rw [div_lt_one hK]; exact lt_of_le_of_lt (by exact_mod_cast hN j) hRK'
  have hω0 : 0 ≤ ω := prod_nonneg fun j _ => inv_nonneg.mpr (by linarith [hlt j])
  have hω : ω ≤ (1 - (R:ℝ)/K)⁻¹ := by
    have hs : ∑ j ∈ W, ((N j).card:ℝ)/K ≤ R/K := by
      rw [← sum_div]
      refine div_le_div_of_nonneg_right ?_ hK.le
      exact_mod_cast (sum_le_sum_of_subset (filter_subset _ _)).trans hR
    have hR1 : (R:ℝ)/K < 1 := (div_lt_one hK).mpr hRK'
    refine (inverse_prod W _ (fun j _ => by positivity) (hs.trans_lt hR1)).trans ?_
    exact inv_anti₀ (by linarith) (by linarith)
  have hleft : ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, seenRow p h K A a (N j) ≤
      α * ω * ∑ A ∈ powersetCard K univ with Disjoint C A, g A := by
    rw [mul_sum,sum_filter,sum_filter]
    refine sum_le_sum fun A _ => ?_
    by_cases haA : a ∈ A
    · rw [if_pos haA,split]
      by_cases hd : Disjoint C A
      · rw [if_pos hd]
        have h1 : ∏ j ∈ V, seenRow p h K A a (N j) = α := by
          refine prod_congr rfl fun j hj => ?_
          have haj := (mem_filter.mp hj).2
          have hd1 : ¬ Disjoint (N j) A := fun h => disjoint_left.mp h haj haA
          have hd2 : Disjoint ((N j).erase a) A :=
            disjoint_of_subset_left (fun x hx => mem_biUnion.mpr ⟨j,hj,hx⟩) hd
          simp [seenRow,haj,hd1,hd2,n]
        have h2 : ∏ j ∈ W, seenRow p h K A a (N j) ≤ ω * g A := by
          unfold g
          rw [if_pos haA,← prod_mul_distrib]
          exact prod_le_prod (fun j _ => seenRow_nonneg hp hp1 hh.le _ _ _) fun j hj =>
            ordinary_row hp hp1 (mem_filter.mp hj).2 ((hN j).trans_lt hRK)
        rw [h1]
        calc α * ∏ j ∈ W, seenRow p h K A a (N j) ≤ α * (ω * g A) :=
              mul_le_mul_of_nonneg_left h2 hα
          _ = _ := by ring
      · rw [if_neg hd]
        obtain ⟨x,hx,hxA⟩ := not_disjoint_iff.mp hd
        obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp hx
        have haj := (mem_filter.mp hj).2
        have hd1 : ¬ Disjoint (N j) A := fun h => disjoint_left.mp h haj haA
        have hd2 : ¬ Disjoint ((N j).erase a) A := fun h => disjoint_left.mp h hxj hxA
        have : seenRow p h K A a (N j) = 0 := by simp [seenRow,haj,hd1,hd2]
        rw [prod_eq_zero hj this,zero_mul]
    · rw [if_neg haA]
      split
      · exact mul_nonneg (mul_nonneg hα hω0) (hg A)
      · exact le_rfl
  have hright : β * ∑ A ∈ powersetCard K univ with C ⊆ A, g A ≤
      ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, plainRow p K A (N j) := by
    rw [mul_sum,sum_filter,sum_filter]
    refine sum_le_sum fun A _ => ?_
    have h0 : 0 ≤ ∏ j, plainRow p K A (N j) := prod_nonneg fun j _ => plainRow_nonneg hp hp1 A _
    by_cases hC : C ⊆ A
    · rw [if_pos hC]
      by_cases haA : a ∈ A
      · rw [if_pos haA,split]
        unfold g
        rw [if_pos haA]
        refine mul_le_mul_of_nonneg_right ?_
          (prod_nonneg fun j _ => plainRow_nonneg hp hp1 A _)
        refine prod_le_prod (fun j _ => div_nonneg (by linarith) (falling_nonneg _ _))
          fun j hj => ?_
        have hsub : N j ⊆ A := fun x hx => by
          by_cases hxa : x = a
          · exact hxa ▸ haA
          · exact hC (mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨hxa,hx⟩⟩)
        unfold plainRow
        rw [if_pos hsub]
        refine le_add_of_nonneg_right ?_
        split
        · exact div_nonneg hp (falling_nonneg _ _)
        · exact le_rfl
      · unfold g
        rw [if_neg haA,if_neg haA,mul_zero]
    · rw [if_neg hC]
      split
      · exact h0
      · exact le_rfl
  have hKQ : ((K:ℝ)-R)^C.card ≤ falling (K-Q.card) C.card := by
    rcases hcount with h0 | h0
    · simp [h0,falling]
    · have h1 := Nat.pow_sub_le_descFactorial (K-Q.card) C.card
      have h2 : (K:ℝ) - R ≤ ((K - Q.card + 1 - C.card : ℕ):ℝ) := by
        rw [← Nat.cast_sub hRK.le]
        exact_mod_cast (by omega : K - R ≤ K - Q.card + 1 - C.card)
      refine (pow_le_pow_left₀ (by linarith) h2 _).trans ?_
      unfold falling
      exact_mod_cast h1
  have hKR : 0 < (K:ℝ)-R := by linarith
  have hKQ0 : 0 < falling (K-Q.card) C.card := lt_of_lt_of_le (pow_pos hKR _) hKQ
  have hkey : α * (falling n C.card / falling (K-Q.card) C.card) ≤ β := by
    by_cases hz : ∃ j ∈ V, falling n ((N j).card-1) = 0
    · obtain ⟨j,hj,h0⟩ := hz
      have : α = 0 := prod_eq_zero hj (by rw [h0,div_zero])
      rw [this,zero_mul]
      exact prod_nonneg fun j _ => div_nonneg (by linarith) (falling_nonneg _ _)
    push Not at hz
    have h1 : falling n C.card ≤ ∏ j ∈ V, falling n ((N j).card-1) := by
      rw [hCc]; unfold falling; exact_mod_cast descFactorial_sum_le V n _
    have h2 : ((K:ℝ)-R)^C.card = ∏ j ∈ V, ((K:ℝ)-R)^((N j).card-1) := by
      rw [hCc,prod_pow_eq_pow_sum]
    calc α * (falling n C.card / falling (K-Q.card) C.card) ≤
          α * ((∏ j ∈ V, falling n ((N j).card-1)) / ((K:ℝ)-R)^C.card) := by
            refine mul_le_mul_of_nonneg_left ?_ hα
            exact div_le_div₀ (prod_nonneg fun _ _ => falling_nonneg _ _) h1 (pow_pos hKR _) hKQ
      _ = ∏ j ∈ V, p/h/((K:ℝ)-R)^((N j).card-1) := by
            rw [h2,← prod_div_distrib,← prod_mul_distrib]
            refine prod_congr rfl fun j hj => ?_
            have := hz j hj
            field_simp
      _ ≤ β := by
        refine prod_le_prod (fun j _ => by positivity) fun j hj => ?_
        have hc := card_pos.mpr ⟨a,(mem_filter.mp hj).2⟩
        obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
        have hsR : (N j).card ≤ R := hN j
        have hsu := hu j
        rw [hs] at hsR hsu ⊢
        rw [Nat.succ_sub_one]
        have hf0 : 0 < falling K (s+1) := falling_pos (by omega)
        have e1 : falling K (s+1) ≤ K * (K:ℝ)^s := by
          have : falling K (s+1) ≤ (K:ℝ)^(s+1) := by
            unfold falling; exact_mod_cast Nat.descFactorial_le_pow K (s+1)
          rwa [pow_succ'] at this
        have e2 : 1 - (u:ℝ)*R/K ≤ (((K:ℝ)-R)/K)^s := by
          have hR1 : (R:ℝ)/K ≤ 1 := ((div_lt_one hK).mpr hRK').le
          have hb := one_add_mul_le_pow (a:=-((R:ℝ)/K)) (by linarith) s
          have : ((K:ℝ)-R)/K = 1 + -((R:ℝ)/K) := by field_simp; ring
          rw [this]
          refine le_trans ?_ hb
          have hsu' : (s:ℝ) ≤ u := by exact_mod_cast (by omega : s ≤ u)
          have h3 : 0 ≤ (R:ℝ)/K := by positivity
          have := mul_le_mul_of_nonneg_right hsu' h3
          rw [mul_div_assoc]; linarith
        have e3 : p*K*(K:ℝ)^s ≤ h*(1-p)*((K:ℝ)-R)^s := by
          have h4 : p*K ≤ h*(1-p)*(((K:ℝ)-R)/K)^s :=
            hbal.trans (mul_le_mul_of_nonneg_left e2 (mul_nonneg hh.le (by linarith)))
          rw [div_pow,mul_div_assoc',le_div_iff₀ (by positivity)] at h4
          exact h4
        rw [div_div,div_le_div_iff₀ (by positivity) hf0]
        calc p * falling K (s+1) ≤ p*(K*(K:ℝ)^s) := mul_le_mul_of_nonneg_left e1 hp
          _ = p*K*(K:ℝ)^s := by ring
          _ ≤ _ := e3
          _ = _ := by ring
  have hG : 0 ≤ ∑ A ∈ powersetCard K univ with C ⊆ A, g A := sum_nonneg fun A _ => hg A
  have hswap' : ∑ A ∈ powersetCard K univ with Disjoint C A, g A ≤
      falling n C.card / falling (K-Q.card) C.card *
        ∑ A ∈ powersetCard K univ with C ⊆ A, g A := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hKQ0,mul_comm]
    exact hswap
  calc _ ≤ _ := hleft
    _ ≤ α * ω * (falling n C.card / falling (K-Q.card) C.card *
        ∑ A ∈ powersetCard K univ with C ⊆ A, g A) :=
          mul_le_mul_of_nonneg_left hswap' (mul_nonneg hα hω0)
    _ = ω * ((α * (falling n C.card / falling (K-Q.card) C.card)) *
        ∑ A ∈ powersetCard K univ with C ⊆ A, g A) := by ring
    _ ≤ ω * (β * ∑ A ∈ powersetCard K univ with C ⊆ A, g A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkey hG) hω0
    _ ≤ (1 - (R:ℝ)/K)⁻¹ * ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, plainRow p K A (N j) :=
          mul_le_mul hω hright (mul_nonneg (prod_nonneg fun j _ =>
            div_nonneg (by linarith) (falling_nonneg _ _)) hG)
            (inv_nonneg.mpr (by
              have : (R:ℝ)/K < 1 := (div_lt_one hK).mpr hRK'
              linarith))

#print axioms JointRanks.Rare.ordinary_row
#print axioms JointRanks.Rare.rare_compare
end JointRanks.Rare
