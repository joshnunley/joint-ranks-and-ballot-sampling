import OneBallot
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The potential comparison for selecting the lottery. The gain vector
can depend on the complete history. We use the actual multiplicative
update, and allow an arbitrary positive learning rate. -/
noncomputable section
namespace JointRanks
open Finset

theorem log_quad {x : ℝ} (h : 0 ≤ x) :
    x - x^2/2 ≤ Real.log (1+x) := by
  apply le_trans _ (Real.le_log_one_add_of_nonneg h)
  rw [le_div_iff₀ (by positivity : 0 < x + 2)]
  linarith only [show 0 ≤ x^3 by positivity]

variable {A : Type} [Fintype A]

def weights (η : ℝ) (g : ℕ → A → ℝ) : ℕ → A → ℝ
  | 0 => fun _ => 1
  | t+1 => fun i => weights η g t i * (1 + η * g t i)

def prob (w : A → ℝ) (i : A) := w i / ∑ j, w j

variable {η : ℝ} {g : ℕ → A → ℝ}

omit [Fintype A] in
theorem weight_pos (hη : 0 < η) (hg : ∀ t i, 0 ≤ g t i)
    (t : ℕ) (i : A) : 0 < weights η g t i := by
  induction t with
  | zero => simp [weights]
  | succ t ih =>
    rw [weights]
    have := hg t i
    positivity

theorem total_pos {w : A → ℝ} (h : ∀ i, 0 < w i) (a : A) :
    0 < ∑ i, w i :=
  (h a).trans_le (single_le_sum (s:=univ) (f:=w) (fun i _ => (h i).le) (mem_univ a))

theorem log_increment {w b : A → ℝ} (hη : 0 < η)
    (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (a : A) :
    Real.log (∑ i, w i * (1 + η * b i)) - Real.log (∑ i, w i) ≤
      η * (∑ i, prob w i * b i) := by
  have h := total_pos hw a
  have h' := total_pos (w:=fun i => w i * (1 + η * b i))
    (fun i => mul_pos (hw i) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hη.le (hb i)))) a
  rw [← Real.log_div h'.ne' h.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos h' h)).trans
  apply le_of_eq
  rw [sub_eq_iff_eq_add]
  rw [div_eq_iff h.ne',add_mul,one_mul,add_comm]
  simp only [mul_add,mul_one,sum_add_distrib]
  rw [show η * (∑ i, prob w i * b i) = ∑ i, η * (prob w i * b i) by rw [mul_sum],sum_mul]
  unfold prob
  congr 1
  apply sum_congr rfl
  intro i _
  field_simp

theorem individual_increment {x u : ℝ} (hη : 0 < η) (hx : 0 < x)
    (hu : 0 ≤ u) (hu' : u ≤ 2) :
    η * u - 2*η^2 ≤ Real.log (x * (1 + η * u)) - Real.log x := by
  rw [Real.log_mul hx.ne' (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (show u^2 ≤ 4 by nlinarith) (sq_nonneg η)
  linarith only [hh,log_quad (mul_nonneg hη.le hu)]

#print axioms log_quad
#print axioms weight_pos
#print axioms log_increment
#print axioms individual_increment
end JointRanks
