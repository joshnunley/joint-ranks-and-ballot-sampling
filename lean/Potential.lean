import WeightUpdate
import KernelCharge

/-! Three monotone changes pay for the whole tail of a single ballot.
All are finite at the initial mass zero. -/
noncomputable section
namespace JointRanks
open Real
variable {S c j R : ℝ}

def reserve (R S : ℝ) := log ((1+S+R)/(1+S))
def late (S : ℝ) := log (max S 1) - 1 / max S 1
def spent (S : ℝ) := min S 2

theorem lower_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1-y/x ≤ log x-log y := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  linarith only [h]

theorem reserve_step (hr : 1 ≤ R) (hs : 0 ≤ S) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hj : R+S ≤ j) :
    8*c/(j*(1+S)) ≤ 32/R * (reserve R S - reserve R (S+c)) := by
  have hr' : 0 < R := by linarith
  have hj' : 0 < j := by linarith
  have h := lower_log (x:=(1+S+R)/(1+S)) (y:=(1+(S+c)+R)/(1+(S+c)))
    (by positivity) (by positivity)
  have he : 1-((1+(S+c)+R)/(1+(S+c)))/((1+S+R)/(1+S)) =
      R*c/((1+(S+c))*(1+S+R)) := by field_simp; ring
  rw [he] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32/R))
  have hd : (1+(S+c))*(1+S+R) ≤ (2*(1+S))*(2*j) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hd hc
  field_simp
  linarith only [hh]

theorem late_mono : Monotone late := by
  intro x y h
  have hx := zero_lt_one.trans_le (le_max_right x (1:ℝ))
  have he := max_le_max h (le_refl (1:ℝ))
  exact sub_le_sub (log_le_log hx he) (one_div_le_one_div_of_le hx he)

theorem late_step (hs : 1 ≤ S) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c/S ≤ late (S+c) - late S := by
  have hs' : 0 < S := by linarith
  have h : c/(S+c) ≤ log (S+c)-log S :=
    (show c/(S+c) = 1-S/(S+c) by field_simp; ring).trans_le
      (lower_log (by positivity) hs')
  have he : c/S - c/(S+c) ≤ 1/S - 1/(S+c) := by
    field_simp
    linarith only [mul_nonneg hc (sub_nonneg.mpr hc')]
  simp only [late,max_eq_left hs,max_eq_left (show 1 ≤ S+c by linarith)]
  linarith only [h,he]

theorem spent_step (hs : S ≤ 1) (hc' : c ≤ 1) :
    spent (S+c) - spent S = c := by
  simp only [spent,min_eq_left (show S+c ≤ 2 by linarith),min_eq_left (show S ≤ 2 by linarith)]
  ring

#print axioms lower_log
#print axioms reserve_step
#print axioms late_mono
#print axioms late_step
#print axioms spent_step
end JointRanks
