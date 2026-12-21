import TailStep

/-! Finite charge sum, including an empty list. The position at index i
is R+i where R=r+1. In the nonempty case J is the last position. -/
noncomputable section
namespace JointRanks
open Finset Real
variable {R J D : ℝ} {n : ℕ} {c : ℕ → ℝ}

def collected (c : ℕ → ℝ) (t : ℕ) := ∑ i ∈ range t, c i

def allowance (R J D : ℝ) :=
  (32*log (1+R) + 2)/R + (log J + 1)/D^2

theorem collected_bounds (h : ∀ i < n, 0 ≤ c i ∧ c i ≤ 1) :
    0 ≤ collected c n ∧ collected c n ≤ n := by
  refine ⟨sum_nonneg (fun i hi => (h i (mem_range.mp hi)).1),?_⟩
  exact (sum_le_sum (s:=range n) (fun i hi => (h i (mem_range.mp hi)).2)).trans_eq
    (by simp)

theorem account_upper (hr : 1 ≤ R) (hj : 1 ≤ J) {S : ℝ} (hs : 0 ≤ S) (hs' : S ≤ J) :
    account R D S - account R D 0 ≤ allowance R J D := by
  have hr' : 0 < R := by linarith
  have ht : 0 ≤ reserve R S := log_nonneg ((one_le_div (by positivity : 0 < 1+S)).mpr
    (le_add_of_nonneg_right hr'.le))
  have hl : late S ≤ log J :=
    (late_mono hs').trans (by rw [late,max_eq_left hj]; exact sub_le_self _ (by positivity))
  have h0 : account R D 0 = 0 := by norm_num [account,late,spent]
  rw [h0,sub_zero,allowance,account,add_div (32*log (1+R))]
  apply add_le_add _ (div_le_div_of_nonneg_right (add_le_add_left hl _) (sq_nonneg _))
  apply add_le_add _ (div_le_div_of_nonneg_right (min_le_right _ _) hr'.le)
  have he : reserve R 0 = log (1+R) := by simp [reserve]
  rw [he,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ ht)
    (by norm_num)) hr'.le

theorem charge_sum (hr : 1 ≤ R) (hj : 1 ≤ J) (hm : (n:ℝ) ≤ J)
    (h : ∀ i < n, 0 ≤ c i ∧ c i ≤ 1)
    (s : ℕ → ℕ) (hdeg : ∀ i < n, 0 < s i ∧
      ((s i:ℝ) = D ∨ 3*(R+i) ≤ 16*(s i:ℝ)^2)) :
    (∑ i ∈ range n, c i / (R+i) * kernel (s i) (collected c i / (R+i))) ≤
      allowance R J D := by
  have ht (i : ℕ) (hi : i ∈ range n) :
      c i / (R+i) * kernel (s i) (collected c i / (R+i)) ≤
      account R D (collected c (i+1)) - account R D (collected c i) := by
    have hin := mem_range.mp hi
    obtain ⟨hp,hb⟩ := collected_bounds (n:=i) (c:=c)
      (fun j hj => h j (hj.trans hin))
    rw [show collected c (i+1) = collected c i + c i from sum_range_succ _ _]
    exact payment_step hr hp (h i hin).1 (h i hin).2 (by linarith)
      (hdeg i hin).1 (hdeg i hin).2
  have he := sum_le_sum ht
  rw [sum_range_sub (fun i => account R D (collected c i)),show collected c 0 = 0 by
    simp [collected]] at he
  obtain ⟨hp,hb⟩ := collected_bounds h
  exact he.trans (account_upper hr hj hp (hb.trans hm))

#print axioms collected_bounds
#print axioms account_upper
#print axioms charge_sum
end JointRanks
