import HideMix
import ModeChance

/-! Repair of two measures that nearly agree. Small masses are added at the modes of the
binomial laws, so that the remaining errors are one-sided and small in relative size. -/
noncomputable section
namespace JointRanks.Hide
open Finset JointRanks.Degree

/-- The mode of the count j among n+2 trials with one flag and one gap in reserve. -/
def spotAt (n : ℕ) (j : Fin (n+1)) : ℝ := ((j.val:ℝ)+1)/((n:ℝ)+2)

def pat (n j : ℕ) (z : ℝ) : ℝ := z^j*(1-z)^(n-j)

theorem spotAt_facts (n : ℕ) (j : Fin (n+1)) : 0 < spotAt n j ∧ spotAt n j < 1 := by
  have h : (j.val:ℝ)+1 ≤ (n:ℝ)+1 := by exact_mod_cast j.isLt
  unfold spotAt
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

theorem pat_pos (n j : ℕ) (i : Fin (n+1)) : 0 < pat n j (spotAt n i) := by
  obtain ⟨h0,h1⟩ := spotAt_facts n i
  exact mul_pos (pow_pos h0 _) (pow_pos (by linarith) _)

theorem pat_chance (n j : ℕ) (z : ℝ) : (n.choose j:ℝ)*pat n j z = chance n z j := by
  unfold pat chance; ring

theorem pat_mode (n : ℕ) (j : Fin (n+1)) :
    1/pat n j (spotAt n j) ≤ 8*√((j.val:ℝ)+1)*n.choose j := by
  obtain ⟨h0,h1⟩ := spotAt_facts n j
  have hg := pat_pos n j j
  have hj := Nat.lt_succ_iff.mp j.isLt
  have h2 := mode_low (N:=n+2) (j:=j.val+1) (Nat.succ_pos _) (by omega)
  have e1 : ((j.val+1:ℕ):ℝ)/((n+2:ℕ):ℝ) = spotAt n j := by unfold spotAt; push_cast; rfl
  rw [e1] at h2
  set y := spotAt n j with hy
  have hn2 : (0:ℝ) < (n:ℝ)+2 := by positivity
  have ey : ((n:ℝ)+2)*y = (j.val:ℝ)+1 := by rw [hy]; unfold spotAt; field_simp
  have h3 : √(((n+2:ℕ):ℝ)*y*(1-y)) ≤ √((j.val:ℝ)+1) := by
    refine Real.sqrt_le_sqrt ?_
    push_cast
    rw [ey]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have h4 : chance (n+2) y (j.val+1) ≤ n.choose j*pat n j y := by
    have c1 : ((n+2:ℕ):ℝ)*(n+1).choose j = (n+2).choose (j+1)*((j.val+1:ℕ):ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (n+1) j
    have c2 : ((n+1:ℕ):ℝ)*n.choose j = (n+1).choose j*((n:ℝ)+1-j.val) := by
      have h5 := Nat.choose_mul_succ_eq n j.val
      have h6 : ((n.choose j*(n+1):ℕ):ℝ) = (((n+1).choose j*(n+1-j):ℕ):ℝ) := by exact_mod_cast h5
      push_cast [Nat.cast_sub (show j.val ≤ n+1 by omega)] at h6 ⊢
      linarith
    have ez : ((n:ℝ)+2)*(1-y) = (n:ℝ)+1-j.val := by linarith
    have e2 : chance (n+2) y (j.val+1) = ((n+2).choose (j+1)*(y*(1-y)))*pat n j y := by
      unfold chance pat
      rw [show n+2-(j.val+1) = (n-j.val)+1 by omega,pow_succ,pow_succ]; ring
    rw [e2]
    refine mul_le_mul_of_nonneg_right ?_ hg.le
    push_cast at c1 c2
    rw [← ey] at c1
    rw [← ez] at c2
    have c3 : ((n+1).choose j:ℝ) = (n+2).choose (j+1)*y := by
      have := mul_left_cancel₀ hn2.ne' (c1.trans (by ring :
        ((n+2).choose (j.val+1):ℝ)*(((n:ℝ)+2)*y) = ((n:ℝ)+2)*((n+2).choose (j.val+1)*y)))
      exact this
    rw [c3] at c2
    have c4 : 0 ≤ ((n+2).choose (j.val+1):ℝ)*(y*(1-y)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h0.le (by linarith))
    have hn1 : (0:ℝ) < (n:ℝ)+1 := by positivity
    rw [← mul_le_mul_iff_right₀ hn1,c2]
    nlinarith
  rw [div_le_iff₀ hg]
  refine h2.trans ?_
  calc _ ≤ 8*√((j.val:ℝ)+1)*(n.choose j*pat n j y) := by
        refine mul_le_mul (by gcongr) h4 (chance_nonneg h0.le h1.le _) (by positivity)
    _ = _ := by ring

theorem chance_mean (n : ℕ) (z : ℝ) : ∑ j ∈ range (n+1), (j:ℝ)*chance n z j = n*z := by
  have h := congrArg (Polynomial.eval z) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_X,Polynomial.eval_natCast,Polynomial.eval_one,
    bernsteinPolynomial,nsmul_eq_mul] at h
  rw [← h]
  exact sum_congr rfl fun k _ => by unfold chance; ring

/-- Mean of the root of the count. -/
theorem root_mean (n : ℕ) (i : Fin (n+1)) :
    ∑ j : Fin (n+1), √((j.val:ℝ)+1)*chance n (spotAt n i) j ≤ 2*√((i.val:ℝ)+1) := by
  obtain ⟨h0,h1⟩ := spotAt_facts n i
  set y := spotAt n i with hy
  have hc := chance_nonneg (N:=n) h0.le h1.le
  have hq : (0:ℝ) < √((i.val:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  set q := √((i.val:ℝ)+1) with hqd
  have hq2 : q^2 = (i.val:ℝ)+1 := Real.sq_sqrt (by positivity)
  have hmean : ∑ j : Fin (n+1), (j.val:ℝ)*chance n y j = n*y := by
    rw [← Finset.sum_range (fun j => (j:ℝ)*chance n y j)]
    exact chance_mean n y
  have hsum : ∑ j : Fin (n+1), chance n y j = 1 := by
    rw [← Finset.sum_range (fun j => chance n y j)]; exact chance_sum n y
  have h3 (j : Fin (n+1)) : √((j.val:ℝ)+1)*chance n y j ≤
      (((j.val:ℝ)*chance n y j+chance n y j)/q+q*chance n y j)/2 := by
    have h4 : √((j.val:ℝ)+1) ≤ (((j.val:ℝ)+1)/q+q)/2 := by
      have h5 := Real.sq_sqrt (by positivity : (0:ℝ) ≤ (j.val:ℝ)+1)
      set w := √((j.val:ℝ)+1)
      rw [← h5,le_div_iff₀ (by norm_num),div_add' _ _ _ hq.ne',le_div_iff₀ hq]
      nlinarith [sq_nonneg (w-q)]
    calc _ ≤ (((j.val:ℝ)+1)/q+q)/2*chance n y j := mul_le_mul_of_nonneg_right h4 (hc _)
      _ = _ := by ring
  refine (sum_le_sum fun j _ => h3 j).trans ?_
  rw [← sum_div,sum_add_distrib,← sum_div,sum_add_distrib,← mul_sum,hmean,hsum]
  have h6 : (n:ℝ)*y ≤ (i.val:ℝ)+1 := by
    rw [hy]; unfold spotAt
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) i.val]
  have h7 : (1:ℝ) ≤ q^2 := by rw [hq2]; linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  rw [← hq2] at h6
  rw [div_le_iff₀ (by norm_num),div_add' _ _ _ hq.ne',div_le_iff₀ hq]
  nlinarith

#print axioms JointRanks.Hide.root_mean
end JointRanks.Hide
