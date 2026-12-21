import RankCharge

/-! A ballot orders the actual measure on names. The same rank charges
account for its total cost and the shortfall to each candidate. -/
noncomputable section
namespace JointRanks
open Finset
variable {m r n D : ℕ} {z : ℕ → ℝ}

theorem prefix_sum (hz : ∀ i, 0 ≤ z i) (j r : ℕ) (w : ℝ) :
    prefixCost j w ((List.range r).map z) =
      ∑ i ∈ range r, z i * (max (w-collected z (i+1)) 0 / ((j:ℝ)+i)) := by
  induction r generalizing j w z with
  | zero => simp [prefixCost]
  | succ r ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,prefixCost,
      ih (z:=z ∘ Nat.succ) (fun i => hz (i+1)),sum_range_succ']
    simp only [Nat.cast_zero,add_zero,Function.comp_apply,
      show collected z (0+1) = z 0 by simp [collected]]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    have hc : collected z (i+1+1) = collected (z ∘ Nat.succ) (i+1) + z 0 :=
      sum_range_succ' _ _
    have hu := collected_nonneg (z:=z ∘ Nat.succ) (fun t => hz _) (i+1)
    rw [hc,Nat.cast_add,Nat.cast_add,Nat.cast_one,
      show (j:ℝ)+1+i = j+(i+1:ℝ) by ring]
    congr 2
    rcases le_total 0 (w-z 0) with h|h
    · rw [max_eq_left h]
      congr 1
      ring
    · rw [max_eq_right h,max_eq_right (by linarith : 0-collected (z ∘ Nat.succ) (i+1) ≤ 0),
        max_eq_right (by linarith : w-(collected (z ∘ Nat.succ) (i+1)+z 0) ≤ 0)]

theorem list_collected (z : ℕ → ℝ) (r : ℕ) :
    ((List.range r).map z).sum = collected z r := by
  induction r with
  | zero => simp [collected]
  | succ r ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp [collected,sum_range_succ]

theorem split_cost (hz : ∀ i, 0 ≤ z i) (h : r+n ≤ m) :
    (∑ i ∈ range m, z i * rankCharge D r n z i) =
      prefixCost 1 1 ((List.range r).map z) +
      tailCost ((r:ℝ)+1) (max (1-collected z r) 0) n (fun i => z (r+i))
        (fun i => degreeAt D ((r:ℝ)+1+i)) := by
  rw [← sum_subset (range_mono h) (by
    intro i _ hi
    have h₁ : ¬i < r+n := mt mem_range.mpr hi
    have h₂ : ¬i < r := by omega
    simp [rankCharge,h₁,h₂] : ∀ i ∈ range m, i ∉ range (r+n) →
      z i * rankCharge D r n z i = 0), sum_range_add,prefix_sum hz]
  congr 1
  · apply sum_congr rfl
    intro i hi
    simp [rankCharge,mem_range.mp hi,add_comm]
  · apply sum_congr rfl
    intro i hi
    simp only [rankCharge,if_neg (by omega : ¬r+i < r),
      if_pos (Nat.add_lt_add_left (mem_range.mp hi) r),Nat.cast_add,
      show (r:ℝ) + i + 1 = r+1+(i:ℝ) by ring, Nat.add_sub_cancel_left]
    rfl

variable [NeZero m] {A : Type} [Fintype A]

/-- Only indices strictly below m are read by the rule. -/
def pos (m : ℕ) [NeZero m] (i : ℕ) : Fin m := ⟨i%m,Nat.mod_lt _ (NeZero.pos m)⟩

theorem pos_val {i : ℕ} (h : i < m) : (pos m i).val = i := Nat.mod_eq_of_lt h

@[simp] theorem pos_fin (i : Fin m) : pos m i.val = i := Fin.ext (pos_val i.isLt)

def ranked (B : Fin m ≃ A) (y : A → ℝ) (i : ℕ) := y (B (pos m i))

def bill (D r n : ℕ) (B : Fin m ≃ A) (y : A → ℝ) (a : A) :=
  rankCharge D r n (ranked B y) (B.symm a).val

theorem ranked_sum (B : Fin m ≃ A) (y : A → ℝ) :
    collected (ranked B y) m = ∑ i, y i := by
  rw [collected, ← Fin.sum_univ_eq_sum_range]
  simpa only [ranked,pos_fin] using B.sum_comp y

theorem bill_split {l : ℝ} {q : A → ℝ} (B : Fin m ≃ A)
    (h : r+n ≤ m) (hy : ∀ a, 0 ≤ l*q a) :
    decomposition l ((r+n:ℕ):ℝ) D r n q (bill D r n B (fun i => l*q i)) := by
  let z := ranked B (fun i => l*q i)
  have hz (i) : 0 ≤ z i := hy _
  refine ⟨(List.range r).map z,fun i => z (r+i),by simp,?_,fun i _ => hz _,
    Nat.cast_le.mpr (by omega),?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact hz _
  rw [list_collected,← split_cost hz h,← Fin.sum_univ_eq_sum_range,← B.sum_comp]
  simp [z,bill,ranked]

#print axioms prefix_sum
#print axioms split_cost
#print axioms ranked_sum
#print axioms bill_split
end JointRanks
