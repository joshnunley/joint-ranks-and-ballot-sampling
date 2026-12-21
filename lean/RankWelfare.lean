import RankCost

/-! A weakly decreasing, nonnegative, normalized utility is enough.
Ties and zero utilities are allowed. -/
noncomputable section
namespace JointRanks
open Finset
variable {m r n D : ℕ} [NeZero m] {A : Type} [Fintype A]
    {B : Fin m ≃ A} {u y : A → ℝ}

def agrees (B : Fin m ≃ A) (u : A → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∑ i, u i) = 1 ∧ ∀ i j : Fin m, i ≤ j → u (B j) ≤ u (B i)

theorem initial_le {a : A} (h : ∀ i, 0 ≤ y i) (g : ℕ → ℝ)
    (hb : ∀ i ≤ (B.symm a).val, g i ≤ ranked B y i) :
    collected g ((B.symm a).val+1) ≤ ∑ i, y i := by
  rw [← ranked_sum B y]
  exact (sum_le_sum fun i hi => hb i (Nat.le_of_lt_succ (mem_range.mp hi))).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (B.symm a).isLt) (fun _ _ _ => h _))

theorem ballot_shortfall (hu : agrees B u) (hy : ∀ i, 0 ≤ y i) (a : A) :
    u a - ∑ i, y i * u i ≤
      max (1-collected (ranked B y) ((B.symm a).val+1)) 0 / ((B.symm a).val+1:ℝ) := by
  have h (i : ℕ) (hi : i ≤ (B.symm a).val) : u a ≤ ranked B u i := by
    have ht : pos m i ≤ B.symm a := Fin.le_def.mpr
      ((pos_val (hi.trans_lt (B.symm a).isLt)).le.trans hi)
    simpa only [ranked,B.apply_symm_apply] using hu.2.2 _ _ ht
  have ha := initial_le (B:=B) (a:=a) hu.1 (fun _ => u a) h
  simp only [collected,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    hu.2.1] at ha
  have hj : 0 < ((B.symm a).val:ℝ)+1 := by positivity
  have hu' := (le_div_iff₀' hj).mpr ha
  have hc := initial_le (B:=B) (a:=a) (y:=fun i => y i * u i)
    (fun i => mul_nonneg (hy i) (hu.1 i)) (fun i => ranked B y i * u a)
    (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hy _))
  let Y := collected (ranked B y) ((B.symm a).val+1)
  have hc' : Y * u a ≤ ∑ i, y i * u i := by
    simpa only [Y,collected,sum_mul] using hc
  calc
    _ ≤ (1-Y) * u a := by linarith
    _ ≤ max (1-Y) 0 * (1/(((B.symm a).val:ℝ)+1)) :=
      mul_le_mul (le_max_left _ _) hu' (hu.1 a) (le_max_right _ _)
    _ = _ := by rw [← mul_div_assoc,mul_one]

theorem bill_welfare (hd : 0 < D) (hj : 0 < r+n) (hu : agrees B u)
    (hy : ∀ i, 0 ≤ y i) (a : A) :
    u a - ∑ i, y i * u i ≤ bill D r n B y a + omitCost m (r+n) :=
  (ballot_shortfall hu hy a).trans (rank_dominates hd (fun _ => hy _) hj (B.symm a).isLt)

#print axioms ballot_shortfall
#print axioms bill_welfare
end JointRanks
