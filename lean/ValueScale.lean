import SampleCompare

/-! Growth of the function V. -/
noncomputable section
namespace JointRanks

theorem attainable_bounded (L : ℝ) : BddAbove (attainable L) :=
  ⟨_,cap (le_max_left L 1) 1 (by norm_num; linarith [le_max_right L (1:ℝ)])⟩

theorem value_mono {L M : ℝ} (h : L ≤ M) : V L ≤ V M := by
  refine csSup_le ⟨_,contains L 1⟩ ?_
  rintro _ ⟨xs,ha,rfl⟩
  refine le_trans ?_ (le_csSup (attainable_bounded M) ⟨xs,ha,rfl⟩)
  rw [score_change L M]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _))

theorem value_ge (L : ℝ) : L ≤ V L :=
  le_csSup (attainable_bounded L) ⟨[],⟨by simp,by simp⟩,by simp [score]⟩

theorem value_low : (1:ℝ)/4 ≤ V 0 := by
  refine le_trans ?_ (zero_bracket 1 one_pos).1
  norm_num [backward,step]

theorem value_lower {L : ℝ} (h : 0 ≤ L) : (1:ℝ)/4 ≤ V L := value_low.trans (value_mono h)

theorem score_scale {L c : ℝ} (hc : 1 ≤ c) (xs : List ℝ) {j : ℕ} {z : ℝ}
    (h : feasible z xs) : score (c*L) j z xs ≤ c*score L j z xs := by
  induction xs generalizing j z with
  | nil => simp [score,mul_assoc]
  | cons x xs ih =>
    have ht : feasible (z-x) xs := by
      refine ⟨fun t ht => h.1 t (by simp [ht]),?_⟩
      have h := h.2
      rw [List.sum_cons] at h
      linarith
    have h1 : 0 ≤ x*(z-x)/j := div_nonneg (mul_nonneg (h.1 x (by simp))
      ((List.sum_nonneg ht.1).trans ht.2)) (Nat.cast_nonneg _)
    rw [score,score,mul_add]
    exact add_le_add (le_mul_of_one_le_left h1 hc) (ih ht)

theorem value_scale {L c : ℝ} (hc : 1 ≤ c) : V (c*L) ≤ c*V L := by
  refine csSup_le ⟨_,contains (c*L) 1⟩ ?_
  rintro _ ⟨xs,ha,rfl⟩
  exact (score_scale hc xs ha).trans
    (mul_le_mul_of_nonneg_left (le_csSup (attainable_bounded L) ⟨xs,ha,rfl⟩) (by linarith))

theorem value_one : V 1 ≤ 1 := by
  have := finite_value (L:=1) 0 (by norm_num)
  rw [this]; simp [backward]

/-- V grows at most linearly. -/
theorem value_upper {L : ℝ} : V L ≤ max 1 L := by
  have h1 : V L ≤ V (max 1 L*1) := value_mono (by rw [mul_one]; exact le_max_right _ _)
  exact h1.trans ((value_scale (le_max_left _ _)).trans
    (mul_le_of_le_one_right (by positivity) value_one))

#print axioms JointRanks.value_scale
#print axioms JointRanks.value_upper
end JointRanks
