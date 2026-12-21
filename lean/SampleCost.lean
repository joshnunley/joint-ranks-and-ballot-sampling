import RankWelfare

/-! The finite-sample recursion pays for both the linear return and
the squared size of the update. -/
noncomputable section
namespace JointRanks
open Finset
variable {m J : ℕ} {η : ℝ} {z : ℕ → ℝ}

def sampleValue (η : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => step j (sampleValue η (j+1) n + η/(2*(j:ℝ)^2))

theorem sample_positive {j : ℕ} (hj : 0 < j) (n : ℕ) :
    0 < sampleValue η j (n+1) := by
  have : 0 < (j:ℝ) := by positivity
  rw [sampleValue,step]
  split
  next h =>
    by_contra! he
    linarith only [h,mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*(j:ℝ)) he]
  next h =>
    apply one_div_pos.mpr
    exact mul_pos (by positivity) (by linarith)

def leftOver (z : ℕ → ℝ) (i : ℕ) := max (1-collected z i) 0

theorem sample_cost_step (hz : ∀ i, 0 ≤ z i) (i : ℕ) (hi : i < J) :
    z i * rankCharge 1 J 0 z i + η/2 * (rankCharge 1 J 0 z i)^2 ≤
      sampleValue η (i+1) (J-i) * leftOver z i ^ 2 -
      sampleValue η (i+1+1) (J-(i+1)) * leftOver z (i+1) ^ 2 := by
  let j := ((i+1:ℕ):ℝ)
  let R := leftOver z i
  let S := leftOver z (i+1)
  let v := sampleValue η (i+1+1) (J-(i+1))
  have hj : 0 < j := by unfold j; positivity
  have hs : 0 ≤ S := le_max_right _ _
  have he : collected z (i+1) = collected z i + z i := sum_range_succ _ _
  have hsr : S ≤ R := max_le_max (by linarith [hz i]) le_rfl
  have hx : z i * S = (R-S)*S := by
    rcases hs.eq_or_lt with h|h
    · simp [← h]
    have h' : 0 < 1-collected z (i+1) := lt_of_not_ge fun h' =>
      h.ne (max_eq_right h').symm
    unfold S R leftOver
    rw [max_eq_left h'.le,max_eq_left (by linarith [hz i] : 0 ≤ 1-collected z i)]
    congr 1
    linarith
  have hb := step_upper (v:=v+η/(2*j^2)) hj hs hsr
  have hc : rankCharge 1 J 0 z i = S/j := by
    simp [rankCharge,hi,S,j,leftOver]
  rw [hc,show J-i = (J-(i+1))+1 by omega,sampleValue]
  apply le_sub_iff_add_le.mpr
  apply le_trans _ hb
  rw [← mul_div_assoc,hx]
  field_simp
  exact le_of_eq (by ring)

theorem sample_cost (hz : ∀ i, 0 ≤ z i) (hJ : J ≤ m) :
    (∑ i ∈ range m, (z i * rankCharge 1 J 0 z i + η/2 * (rankCharge 1 J 0 z i)^2)) ≤
      sampleValue η 1 J := by
  let f (i : ℕ) := sampleValue η (i+1) (J-i) * leftOver z i ^ 2
  have he (i) (_ : i ∈ range m) (hi : i ∉ range J) :
      z i * rankCharge 1 J 0 z i + η/2 * (rankCharge 1 J 0 z i)^2 = 0 := by
    simp [rankCharge,mt mem_range.mpr hi]
  rw [← sum_subset (range_mono hJ) he]
  apply (sum_le_sum fun i hi => sample_cost_step (η:=η) hz i (mem_range.mp hi)).trans
  change (∑ i ∈ range J, (f i - f (i+1))) ≤ _
  rw [sum_range_sub']
  simp [f,leftOver,collected,sampleValue]

variable [NeZero m] {A : Type} [Fintype A] {y : A → ℝ}
def sampleCharge (J : ℕ) (B : Fin m ≃ A) (y : A → ℝ) := bill 1 J 0 B y

theorem sample_bill (B : Fin m ≃ A) (hy : ∀ i, 0 ≤ y i) (hJ : J ≤ m) :
    (∑ i, (y i * sampleCharge J B y i + η/2 * (sampleCharge J B y i)^2)) ≤
      sampleValue η 1 J := by
  have hb := sample_cost (η:=η) (z:=ranked B y) (fun _ => hy _) hJ
  rw [← Fin.sum_univ_eq_sum_range] at hb
  rw [← B.sum_comp]
  simpa only [sampleCharge,bill,Equiv.symm_apply_apply,ranked,pos_fin] using hb

#print axioms sample_positive
#print axioms sample_cost_step
#print axioms sample_cost
#print axioms sample_bill
end JointRanks
