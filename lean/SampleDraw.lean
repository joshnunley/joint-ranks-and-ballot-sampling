import SampleCost
import SampleStep

/-! A single draw. Only the first J occupants are accessed. The score
increment is feasible for the unit cap, even if the current prediction
on another coordinate is much larger than one. -/
noncomputable section
namespace JointRanks
open Finset
variable {m J : ℕ} [NeZero m] {η l : ℝ} {A : Type}
    {B C : Fin m ≃ A} {u y : A → ℝ}

def missed (m J : ℕ) : ℝ := if J < m then 1/((J:ℝ)+1) else 0

theorem sample_inside (y : A → ℝ) (a : A) (ha : (B.symm a).val < J) :
    sampleCharge J B y a = max (1-collected (ranked B y) ((B.symm a).val+1)) 0 /
      ((B.symm a).val+1:ℝ) := by simp [sampleCharge,bill,rankCharge,ha]

theorem sample_outside (y : A → ℝ) (a : A) (ha : ¬(B.symm a).val < J) :
    sampleCharge J B y a = 0 := by simp [sampleCharge,bill,rankCharge,ha]

theorem sample_reads (h : ∀ i : Fin m, i.val < J → B i = C i) (y : A → ℝ) :
    sampleCharge J B y = sampleCharge J C y := by
  funext a
  by_cases ha : (B.symm a).val < J
  · have he : B.symm a = C.symm a := C.eq_symm_apply.mpr
      ((h (B.symm a) ha).symm.trans (B.apply_symm_apply a))
    rw [sample_inside y a ha,sample_inside y a (he ▸ ha),← he]
    have hc : collected (ranked B y) ((B.symm a).val+1) =
        collected (ranked C y) ((B.symm a).val+1) := by
      apply sum_congr rfl
      intro i hi
      have h' := Nat.le_of_lt_succ (mem_range.mp hi)
      simp only [ranked,h (pos m i) (by rw [pos_val (h'.trans_lt (B.symm a).isLt)]; omega)]
    rw [hc]
  have he : ¬(C.symm a).val < J := by
    intro he
    have he' : C.symm a = B.symm a := B.eq_symm_apply.mpr
      ((h (C.symm a) he).trans (C.apply_symm_apply a))
    exact ha (he' ▸ he)
  rw [sample_outside y a ha,sample_outside y a he]

theorem sample_cap (hy : ∀ i, 0 ≤ y i) (a : A) (h1 : η ≤ 1)
    (he : η * sampleCharge J B y a ≠ 0) :
    y a < 1 ∧ y a + η * sampleCharge J B y a ≤ 1 := by
  have hi : (B.symm a).val < J := by
    by_contra h
    simp [sample_outside y a h] at he
  rw [sample_inside y a hi] at he ⊢
  have hb : y a ≤ collected (ranked B y) ((B.symm a).val+1) := by
    rw [collected,sum_range_succ]
    have hp := collected_nonneg (z:=ranked B y) (fun _ => hy _) (B.symm a).val
    simp only [ranked,pos_fin,Equiv.apply_symm_apply]
    exact le_add_of_nonneg_left hp
  have h : 0 < 1-collected (ranked B y) ((B.symm a).val+1) := by
    by_contra! h
    simp [max_eq_right h] at he
  rw [max_eq_left h.le]
  have hj : 1 ≤ (B.symm a).val+1 := by omega
  refine ⟨by linarith,?_⟩
  have hj' : 1 ≤ ((B.symm a).val:ℝ)+1 := by exact_mod_cast hj
  have hd := div_le_self h.le hj'
  linarith [mul_le_of_le_one_left
    (div_nonneg h.le (zero_le_one.trans hj')) h1]

variable [Fintype A]

theorem sample_shortfall (hu : agrees B u) (hy : ∀ i, 0 ≤ y i) (a : A) :
    u a - ∑ i, y i * u i ≤ sampleCharge J B y a + missed m J := by
  apply (ballot_shortfall hu hy a).trans
  by_cases hi : (B.symm a).val < J
  · rw [sample_inside y a hi]
    apply le_add_of_nonneg_right
    unfold missed
    split <;> positivity
  rw [sample_outside y a hi,zero_add,missed,if_pos (by omega : J < m)]
  have h := collected_nonneg (z:=ranked B y) (fun _ => hy _) ((B.symm a).val+1)
  apply (div_le_div_of_nonneg_right (max_le (sub_le_self _ h) zero_le_one)
    (by positivity : 0 ≤ ((B.symm a).val:ℝ)+1)).trans
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_of_not_gt hi))

variable [Nonempty A]
def advance (J : ℕ) (η l : ℝ) (q : A → ℝ) (B : Fin m ≃ A) (i : A) :=
  q i + η * sampleCharge J B (predict 1 l q) i

theorem draw_cost (hl : 0 < l) (hη : 0 < η) (h1 : η ≤ 1) (hJ : J ≤ m)
    (q : A → ℝ) (B : Fin m ≃ A) :
    capital 1 l (advance J η l q B) ≤ capital 1 l q + η * sampleValue η 1 J := by
  have hy := (selection zero_le_one hl q).1
  let y := predict 1 l q
  let Z := sampleCharge J B y
  refine (capital_step zero_le_one hl q (fun i => η*Z i)
    (fun i => sample_cap hy i h1)).trans ?_
  apply add_le_add_right
  apply le_trans _ (mul_le_mul_of_nonneg_left (sample_bill B hy hJ) hη.le)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  change y i * (η*Z i) + (η*Z i)^2/2 ≤ η * (y i * Z i + η/2*(Z i)^2)
  exact le_of_eq (by ring)

#print axioms sample_reads
#print axioms sample_cap
#print axioms sample_shortfall
#print axioms draw_cost
end JointRanks
