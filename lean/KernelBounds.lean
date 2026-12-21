import KernelPolynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The pointwise bounds used by the charge and summation proofs.
For the inverse bound we keep the product form, valid also at p = 0. -/
noncomputable section
namespace JointRanks

private theorem convex_seq (a : ℕ → ℝ) (hz : a 0 = 0) (ho : a 1 = 0)
    (h : ∀ i, 0 ≤ a (i+2) - 2*a (i+1) + a i) (n : ℕ) : 0 ≤ a n := by
  suffices 0 ≤ a n ∧ a n ≤ a (n+1) from this.1
  induction n with
  | zero => simp [hz,ho]
  | succ n ih => exact ⟨ih.1.trans ih.2,by linarith [h n,ih.2]⟩

theorem wave_upper (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    f n p ≤ (n:ℝ)^2 := by
  apply sub_nonneg.mp
  apply convex_seq (fun i => (i:ℝ)^2 - f i p) (by simp) (by simp) _ n
  intro i
  rw [recur]
  push_cast
  linarith [mul_nonneg hp (basics (i+1) hp h1).1]

theorem wave_lower (n : ℕ) {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    (1 - ((n:ℝ)^2-1)*p/3)*(n:ℝ)^2 ≤ f n p := by
  apply sub_nonneg.mp
  apply convex_seq (fun i => f i p - (1 - ((i:ℝ)^2-1)*p/3)*(i:ℝ)^2)
    (by simp) (by simp) _ n
  intro i
  rw [recur]
  have ha := mul_le_mul_of_nonneg_left (wave_upper (i+1) hp h1) hp
  push_cast at ha ⊢
  linarith

theorem kernel_bounds {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ kernel n p ∧ kernel n p ≤ 1 ∧ kernel n p * (n:ℝ)^2 * p ≤ 1 ∧
      1 - ((n:ℝ)^2-1)*p/3 ≤ kernel n p := by
  have hn' : 0 < (n:ℝ)^2 := by positivity
  obtain ⟨ha,hb⟩ := basics n hp h1
  unfold kernel
  refine ⟨div_nonneg ha hn'.le, (div_le_iff₀ hn').mpr ?_, ?_,
    (le_div_iff₀ hn').mpr (wave_lower n hp h1)⟩
  · rw [one_mul]
    exact wave_upper n hp h1
  · rwa [div_mul_cancel₀ _ hn'.ne']

/-- Domination for the tail of the ballot after normalizing by residual
mass. S is the sum of charge factors and Y the sum of earlier weights. -/
theorem minorant {n : ℕ} {z S j Y : ℝ} (hn : 0 < n) (hj : 0 < j)
    (hsize : (n:ℝ)^2 - 1 ≤ 3*j/4) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hs : 0 ≤ S) (hsj : S ≤ j) (hy : S ≤ 4*Y) :
    max (1-z-Y) 0 ≤ (1-z)*kernel n (S/j) := by
  obtain ⟨ha,_,_,hb⟩ := kernel_bounds hn (div_nonneg hs hj.le)
    ((div_le_iff₀ hj).mpr (by simpa using hsj))
  have h : 1-S/4 ≤ kernel n (S/j) := by
    apply le_trans _ hb
    have e : (3*j/4)*(S/j)/3 = S/4 := by field_simp
    linarith [mul_le_mul_of_nonneg_right hsize (div_nonneg hs hj.le)]
  refine max_le ?_ (mul_nonneg (sub_nonneg.mpr hz1) ha)
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hz1),mul_nonneg hz hs]

#print axioms wave_upper
#print axioms wave_lower
#print axioms kernel_bounds
#print axioms minorant
end JointRanks
