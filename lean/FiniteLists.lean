import OneBallot
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Score of a list starting at position j with available mass z.
The terminal return has coefficient L. No upper bound on list length. -/
noncomputable section
namespace JointRanks

def score (L : ℝ) (j : ℕ) (z : ℝ) : List ℝ → ℝ
  | [] => L*z^2
  | x :: xs => x*(z-x)/j + score L (j+1) (z-x) xs

def feasible (z : ℝ) (xs : List ℝ) : Prop := (∀ x ∈ xs, 0 ≤ x) ∧ xs.sum ≤ z

def optimum (L : ℝ) (j : ℕ) (v : ℝ) : Prop :=
  (∀ z xs, feasible z xs → score L j z xs ≤ v*z^2) ∧
  (∀ z : ℝ, 0 < z → ∃ xs, feasible z xs ∧ xs.sum < z ∧ score L j z xs = v*z^2)

theorem tail_bound {L : ℝ} (xs : List ℝ) {j : ℕ} (hj : 0 < j) (cut : 1 ≤ 2*(j : ℝ)*L)
    {z : ℝ} (hx : feasible z xs) : score L j z xs ≤ L*z^2 := by
  induction xs generalizing j z with
  | nil => simp [score]
  | cons x xs ih =>
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    have hL : 0 ≤ L := by
      by_contra! he
      linarith [mul_neg_of_pos_of_neg hj' he]
    have htail : feasible (z-x) xs := by
      refine ⟨fun t ht => hx.1 t (by simp [ht]), ?_⟩
      have h := hx.2
      rw [List.sum_cons] at h
      linarith
    have hpos := List.sum_nonneg htail.1
    have h := step_upper (v:=L) hj' (hpos.trans htail.2)
      (sub_le_self z (hx.1 x (by simp)))
    rw [step, if_pos cut, sub_sub_cancel] at h
    rw [score]
    exact le_trans (add_le_add le_rfl (ih (Nat.succ_pos j)
      (by push_cast; linarith) htail)) h

theorem tail_optimal {L : ℝ} {j : ℕ} (hj : 0 < j) (cut : 1 ≤ 2*(j : ℝ)*L) :
    optimum L j L :=
  ⟨fun _ xs hx => tail_bound xs hj cut hx, fun z hz =>
    ⟨[], ⟨by simp, by simpa using hz.le⟩, by simpa using hz, rfl⟩⟩

theorem prepend {L v : ℝ} {j : ℕ} (hj : 0 < j) (h : optimum L (j+1) v) :
    optimum L j (step j v) := by
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  constructor
  · intro z xs hx
    cases xs with
    | nil =>
      have hz : 0 ≤ z := by simpa using hx.2
      have h0 := h.1 z [] hx
      have ht := step_upper (v:=v) hj' hz (le_refl z)
      simpa [score] using le_trans h0 (show v*z^2 ≤ step j v*z^2 by simpa using ht)
    | cons x xs =>
      have htail : feasible (z-x) xs := by
        refine ⟨fun t ht => hx.1 t (by simp [ht]), ?_⟩
        have hh := hx.2
        rw [List.sum_cons] at hh
        linarith
      have ht := step_upper (v:=v) hj' ((List.sum_nonneg htail.1).trans htail.2)
        (sub_le_self z (hx.1 x (by simp)))
      rw [sub_sub_cancel] at ht
      rw [score]
      exact le_trans (add_le_add le_rfl (h.1 _ xs htail)) ht
  · intro z hz
    obtain ⟨hy,hyz,he⟩ := step_attained (v:=v) hj' hz
    obtain ⟨xs,ha,hb,hc⟩ := h.2 _ hy
    refine ⟨(z-residual j v z)::xs, ⟨?_,?_⟩, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact sub_nonneg.mpr hyz
      · exact ha.1 t ht
    · rw [List.sum_cons]
      linarith
    · rw [List.sum_cons]
      linarith
    · rw [score, sub_sub_cancel, hc]
      exact he

def backward (L : ℝ) (j : ℕ) : ℕ → ℝ
  | 0 => L
  | n+1 => step j (backward L (j+1) n)

theorem optimal {L : ℝ} (n : ℕ) {j : ℕ} (hj : 0 < j)
    (cut : 1 ≤ 2*((j+n : ℕ) : ℝ)*L) : optimum L j (backward L j n) := by
  induction n generalizing j with
  | zero => exact tail_optimal hj (by simpa using cut)
  | succ n ih =>
    rw [backward]
    exact prepend hj (ih (Nat.succ_pos j) (by rw [show j+1+n=j+(n+1) by omega]; exact cut))

#print axioms optimal
end JointRanks
