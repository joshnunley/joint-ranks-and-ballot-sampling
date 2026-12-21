import SampleRule

/-! Finite comparison with the same V(0) as in the table theorem.
The error estimate uses a telescoping majorant of 1/(2 j²). -/
noncomputable section
namespace JointRanks
open Real
variable {η : ℝ}

theorem step_change {j v w e : ℝ} (hj : 0 < j) (he : 0 ≤ e) (h : v ≤ w + e) :
    step j v ≤ step j w + e := by
  obtain ⟨h₀,h₁,ha⟩ := step_attained (v:=v) hj zero_lt_one
  have hb := step_upper (v:=w) hj h₀.le h₁
  have hr : residual j v 1 ^ 2 ≤ 1 := by nlinarith
  simp only [one_pow,mul_one] at ha hb
  linarith only [ha,hb,mul_le_mul_of_nonneg_right h (sq_nonneg (residual j v 1)),
    mul_le_of_le_one_right he hr]

theorem sampling_difference (hη : 0 ≤ η) {j : ℕ} (hj : 0 < j) (J : ℕ) :
    sampleValue η j J ≤ backward 0 j J + η/j := by
  induction J generalizing j with
  | zero => simp [sampleValue,backward,div_nonneg hη]
  | succ J ih =>
    have h : 1 ≤ (j:ℝ) := by exact_mod_cast hj
    rw [sampleValue,backward]
    apply step_change (by positivity) (by positivity)
    have ht := ih (j:=j+1) (Nat.succ_pos j)
    rw [Nat.cast_add,Nat.cast_one] at ht
    apply (add_le_add_left ht _).trans
    rw [add_assoc]
    apply add_le_add_right
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h hη]

theorem sampling_limit_bound (hη : 0 ≤ η) {J : ℕ} (hj : 0 < J) :
    sampleValue η 1 J ≤ V 0 + η := by
  simpa using (sampling_difference hη (j:=1) (by decide) J).trans
    (add_le_add_left (zero_bracket J hj).1 _)

theorem value_change (L M : ℝ) : |V L - V M| ≤ |L-M| := by
  have hb (x : ℝ) : BddAbove (attainable x) :=
    ⟨_,cap (le_max_left x 1) 1 (by norm_num; linarith [le_max_right x (1:ℝ)])⟩
  have h (x y : ℝ) : V x ≤ V y + |x-y| := by
    apply csSup_le (show (attainable x).Nonempty from ⟨_,contains x 1⟩)
    rintro _ ⟨xs,ha,rfl⟩
    have h₁ : score y 1 1 xs ≤ V y := le_csSup (hb y) ⟨xs,ha,rfl⟩
    have h₂ : 0 ≤ xs.sum := List.sum_nonneg ha.1
    have h₃ : (1-xs.sum)^2 ≤ 1 := by nlinarith [ha.2]
    rw [score_change y x]
    exact add_le_add h₁ ((mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) h₃))
  have h' := h M L
  rw [abs_sub_comm M L] at h'
  exact abs_le.mpr ⟨by linarith,by linarith [h L M]⟩

#print axioms step_change
#print axioms sampling_limit_bound
#print axioms value_change
end JointRanks
