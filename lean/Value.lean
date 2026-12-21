import FiniteLists
import Mathlib.Algebra.Order.Archimedean.Real.Basic

noncomputable section
namespace JointRanks

def attainable (L : ℝ) := {w | ∃ xs, feasible 1 xs ∧ w = score L 1 1 xs}
def V (L : ℝ) := sSup (attainable L)

theorem score_change (L M : ℝ) (xs : List ℝ) (j : ℕ) (z : ℝ) :
    score M j z xs = score L j z xs + (M-L)*(z-xs.sum)^2 := by
  induction xs generalizing j z with
  | nil => simp only [score, List.sum_nil]; ring
  | cons x xs ih => rw [score, score, ih (j+1), List.sum_cons]; ring

theorem witness (L : ℝ) (j n : ℕ) (hj : 0 < j) (z : ℝ) (hz : 0 < z) :
    ∃ xs, feasible z xs ∧ xs.sum < z ∧ score L j z xs = backward L j n*z^2 := by
  induction n generalizing j z with
  | zero => exact ⟨[], ⟨by simp, by simpa using hz.le⟩, by simpa using hz, rfl⟩
  | succ n ih =>
    have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
    obtain ⟨hy,hyz,he⟩ := step_attained (v:=backward L (j+1) n) hj' hz
    obtain ⟨xs,ha,hb,hc⟩ := ih _ (Nat.succ_pos j) _ hy
    refine ⟨(z-residual j (backward L (j+1) n) z)::xs, ⟨?_,?_⟩, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact sub_nonneg.mpr hyz
      · exact ha.1 t ht
    · rw [List.sum_cons];linarith
    · rw [List.sum_cons];linarith
    · rw [score, sub_sub_cancel, hc, backward]
      exact he

theorem cap {L M : ℝ} (hle : L ≤ M) (n : ℕ) (cut : 1 ≤ 2*(1+(n:ℝ))*M) :
    backward M 1 n ∈ upperBounds (attainable L) := by
  rintro _ ⟨xs,hx,rfl⟩
  have h := (optimal (L:=M) n (j:=1) (by decide) (by simpa using cut)).1 1 xs hx
  rw [score_change L M] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hle) (sq_nonneg (1-xs.sum))]

theorem contains (L : ℝ) (n : ℕ) : backward L 1 n ∈ attainable L := by
  obtain ⟨xs,hx,_,he⟩ := witness L 1 n (by decide) 1 (by norm_num)
  exact ⟨xs,hx,by simpa using he.symm⟩

theorem interval {L M : ℝ} (hle : L ≤ M) (n : ℕ) (cut : 1 ≤ 2*(1+(n:ℝ))*M) :
    backward L 1 n ≤ V L ∧ V L ≤ backward M 1 n := by
  have hu := cap hle n cut
  exact ⟨le_csSup ⟨_,hu⟩ (contains L n),csSup_le ⟨_,contains L n⟩ hu⟩

theorem finite_value {L : ℝ} (n : ℕ) (cut : 1 ≤ 2*(1+(n:ℝ))*L) :
    V L = backward L 1 n := by
  have h := interval le_rfl n cut
  exact le_antisymm h.2 h.1

theorem zero_bracket (n : ℕ) (hn : 0 < n) :
    backward 0 1 n ≤ V 0 ∧ V 0 ≤ backward (1/(2*(n:ℝ))) 1 n := by
  apply interval (by positivity)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp
  linarith

#print axioms finite_value
#print axioms zero_bracket
end JointRanks
