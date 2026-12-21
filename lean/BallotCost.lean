import TailSum
import Value

/-! Sum y times the actual charges on the initial list and on all
remaining paid positions. The omitted positions have zero cost. -/
noncomputable section
namespace JointRanks
open Finset
variable {ρ J R D : ℝ} {n : ℕ} {y : ℕ → ℝ}

def prefixCost (j : ℕ) (z : ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => x * (max (z-x) 0 / j) + prefixCost (j+1) (max (z-x) 0) xs

theorem initial_clip (L : ℝ) (xs : List ℝ) (h : ∀ x ∈ xs, 0 ≤ x)
    (j : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    ∃ ys, feasible z ys ∧
      prefixCost j z xs + L * (max (z-xs.sum) 0)^2 = score L j z ys := by
  induction xs generalizing j z with
  | nil => exact ⟨[],⟨by simp,by simpa using hz⟩,by simp [prefixCost,score,max_eq_left hz]⟩
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ht := fun a h' => h a (List.mem_cons_of_mem x h')
    have hs : 0 ≤ xs.sum := List.sum_nonneg ht
    let w := max (z-x) 0
    obtain ⟨ys,hy,he⟩ := ih ht (j+1) (show 0 ≤ w from le_max_right _ _)
    have hw : w ≤ z := max_le (by linarith) hz
    have hu : z - (z-w) = w := sub_sub_cancel _ _
    have hv : max (z-(x::xs).sum) 0 = max (w-xs.sum) 0 := by
      rw [List.sum_cons,← sub_sub]
      unfold w
      rcases le_total 0 (z-x) with h1|h1
      · rw [max_eq_left h1]
      rw [max_eq_right h1,max_eq_right (show z-x-xs.sum ≤ 0 by linarith),
        max_eq_right (show 0-xs.sum ≤ 0 by linarith)]
    have hm : x * (w / j) = (z-w)*w / j := by
      unfold w
      rcases le_total 0 (z-x) with h1|h1
      · rw [max_eq_left h1,sub_sub_cancel,mul_div_assoc]
      simp [max_eq_right h1]
    refine ⟨(z-w)::ys,⟨?_,?_⟩,?_⟩
    · intro v hv'
      rcases List.mem_cons.mp hv' with rfl|h'
      · exact sub_nonneg.mpr hw
      exact hy.1 _ h'
    · rw [List.sum_cons]; linarith only [hy.2]
    rw [prefixCost,hv,score,hu,← he,← add_assoc,← hm]

theorem weighted_tail (x j S : ℝ) (s : ℕ) (hρ : 0 ≤ ρ) :
    x * tail s ρ x j S = ρ^2/4 * (factor ρ x / j * kernel s (S/j)) := by
  rcases hρ.eq_or_lt with h|h
  · simp [tail,← h]
  unfold tail factor clip
  rcases le_total (x/ρ) 1 with hl|hl
  · rw [min_eq_left hl]
    simp only [div_eq_mul_inv]
    field_simp
  simp [min_eq_right hl]

def tailCost (R ρ : ℝ) (n : ℕ) (y : ℕ → ℝ) (s : ℕ → ℕ) :=
  ∑ i ∈ range n, y i * tail (s i) ρ (y i) (R+i) (collected (factor ρ ∘ y) i)

theorem tail_cost (hρ : 0 ≤ ρ) (hr : 1 ≤ R) (hj : 1 ≤ J) (hm : (n:ℝ) ≤ J)
    (hy : ∀ i < n, 0 ≤ y i) (s : ℕ → ℕ)
    (hd : ∀ i < n, 0 < s i ∧ ((s i:ℝ) = D ∨ 3*(R+i) ≤ 16*(s i:ℝ)^2)) :
    tailCost R ρ n y s ≤ allowance R J D / 4 * ρ^2 := by
  have hf (i) (hi : i < n) : 0 ≤ (factor ρ ∘ y) i ∧ (factor ρ ∘ y) i ≤ 1 := by
    rcases hρ.eq_or_lt with h|h
    · simp [← h,factor,clip]
    obtain ⟨h0,h1,_⟩ := factor_bounds h (hy i hi)
    exact ⟨h0,h1⟩
  have he := charge_sum hr hj hm hf s hd
  unfold tailCost
  simp_rw [fun i => weighted_tail (y i) (R+i) (collected (factor ρ ∘ y) i) (s i) hρ]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ρ^2/4)).trans_eq (by ring)

theorem ballot_cost (xs : List ℝ) (hx : ∀ x ∈ xs, 0 ≤ x)
    (hj : 1 ≤ J) (hm : (n:ℝ) ≤ J) (hy : ∀ i < n, 0 ≤ y i) (s : ℕ → ℕ)
    (hd : ∀ i < n, 0 < s i ∧ ((s i:ℝ) = D ∨ 3*((xs.length:ℝ)+1+i) ≤ 16*(s i:ℝ)^2)) :
    let R := (xs.length:ℝ)+1
    prefixCost 1 1 xs + tailCost R (max (1-xs.sum) 0) n y s ≤ V (allowance R J D / 4) := by
  intro R
  let L := allowance R J D / 4
  have ht := tail_cost (le_max_right (1-xs.sum) 0) (show 1 ≤ R by unfold R; simp)
    hj hm hy s hd
  obtain ⟨ys,ha,he⟩ := initial_clip L xs hx 1 zero_le_one
  have hb : BddAbove (attainable L) :=
    ⟨_,cap (le_max_left L 1) 0 (by simp; linarith [le_max_right L (1:ℝ)])⟩
  exact (add_le_add le_rfl ht).trans (le_csSup hb ⟨ys,ha,he⟩)

#print axioms initial_clip
#print axioms weighted_tail
#print axioms tail_cost
#print axioms ballot_cost
end JointRanks
