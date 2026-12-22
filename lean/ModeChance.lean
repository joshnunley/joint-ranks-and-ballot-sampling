import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The largest probability of a binomial law with an integer mean. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real

def chance (N : ℕ) (p : ℝ) (k : ℕ) : ℝ := (N.choose k:ℝ)*p^k*(1-p)^(N-k)

theorem chance_nonneg {N : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (k : ℕ) : 0 ≤ chance N p k := by
  have : 0 ≤ 1-p := by linarith
  unfold chance; positivity

theorem chance_sum (N : ℕ) (p : ℝ) : ∑ k ∈ range (N+1), chance N p k = 1 := by
  have h := add_pow p (1-p) N
  rw [add_sub_cancel,one_pow] at h
  rw [h]
  exact sum_congr rfl fun k _ => by unfold chance; ring

theorem chance_variance (N : ℕ) (p : ℝ) :
    ∑ k ∈ range (N+1), ((N:ℝ)*p-k)^2*chance N p k = N*p*(1-p) := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ N)
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_smul,Polynomial.eval_X,Polynomial.eval_natCast,Polynomial.eval_one,
    bernsteinPolynomial,nsmul_eq_mul] at h
  rw [← h]
  exact sum_congr rfl fun k _ => by unfold chance; ring

theorem chance_step {N j : ℕ} (hj : 0 < j) (hjN : j < N) {k : ℕ} (hk : k < N) :
    chance N ((j:ℝ)/N) (k+1)*(((k:ℝ)+1)*((N:ℝ)-j)) = chance N ((j:ℝ)/N) k*(((N:ℝ)-k)*j) := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have h1 : (N.choose (k+1):ℝ)*((k:ℝ)+1) = N.choose k*((N:ℝ)-k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq N k
  have h2 : N-k = N-(k+1)+1 := by omega
  have h3 : 1-(j:ℝ)/N = ((N:ℝ)-j)/N := by field_simp
  unfold chance
  rw [h2,pow_succ,pow_succ,h3]
  calc _ = ((N.choose (k+1):ℝ)*((k:ℝ)+1))*((j:ℝ)/N)^k*(((N:ℝ)-j)/N)^(N-(k+1))*((j:ℝ)/N*((N:ℝ)-j)) := by
        ring
    _ = _ := by rw [h1]; ring

theorem chance_mode {N j : ℕ} (hj : 0 < j) (hjN : j < N) (k : ℕ) (hk : k ≤ N) :
    chance N ((j:ℝ)/N) k ≤ chance N ((j:ℝ)/N) j := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hj' : (0:ℝ) < j := Nat.cast_pos.mpr hj
  have hd : (0:ℝ) < (N:ℝ)-j := sub_pos.mpr (Nat.cast_lt.mpr hjN)
  have hp0 : 0 ≤ (j:ℝ)/N := by positivity
  have hp1 : (j:ℝ)/N ≤ 1 := (div_le_one hN).mpr (Nat.cast_le.mpr hjN.le)
  have hc := chance_nonneg (N:=N) hp0 hp1
  rcases le_total j k with h | h
  · induction k, h using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih =>
      refine le_trans ?_ (ih (by omega))
      have e := chance_step hj hjN (k:=k) (by omega)
      have hk' : (j:ℝ) ≤ k := Nat.cast_le.mpr h
      have hkN : (k:ℝ)+1 ≤ N := by exact_mod_cast hk
      have h1 : ((N:ℝ)-k)*j ≤ ((k:ℝ)+1)*((N:ℝ)-j) := by nlinarith
      have h2 : 0 < ((k:ℝ)+1)*((N:ℝ)-j) := by positivity
      refine le_of_mul_le_mul_right ?_ h2
      rw [e]
      exact mul_le_mul_of_nonneg_left h1 (hc k)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    clear hk
    induction d generalizing k with
    | zero => exact le_rfl
    | succ d ih =>
      have e' : k+(d+1) = k+1+d := by omega
      have h0 : chance N (((k+(d+1):ℕ):ℝ)/N) k ≤ chance N (((k+(d+1):ℕ):ℝ)/N) (k+1) := by
        have e := chance_step hj hjN (k:=k) (by omega)
        have hkj : (k:ℝ)+1 ≤ (k+(d+1):ℕ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) d]
        have hkN : (0:ℝ) < (N:ℝ)-k := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
        have h1 : ((k:ℝ)+1)*((N:ℝ)-(k+(d+1):ℕ)) ≤ ((N:ℝ)-k)*(k+(d+1):ℕ) := by nlinarith
        refine le_of_mul_le_mul_right ?_ (mul_pos hkN hj')
        rw [← e]
        exact mul_le_mul_of_nonneg_left h1 (hc _)
      refine h0.trans ?_
      have h3 := ih (k+1)
      rw [← e'] at h3
      exact h3 hj hjN hj' hd hp0 hp1 hc (by omega)

/-- The mode has probability at least 1/(8σ). -/
theorem mode_low {N j : ℕ} (hj : 0 < j) (hjN : j < N) :
    1 ≤ 8*√((N:ℝ)*((j:ℝ)/N)*(1-(j:ℝ)/N))*chance N ((j:ℝ)/N) j := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hd : (1:ℝ) ≤ (N:ℝ)-j := by
    have : (j:ℝ)+1 ≤ N := by exact_mod_cast hjN
    linarith
  set p := (j:ℝ)/N with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one hN).mpr (Nat.cast_le.mpr hjN.le)
  have eNp : (N:ℝ)*p = j := by rw [hp]; field_simp
  set σ := √((N:ℝ)*p*(1-p)) with hσ
  have h12 : (1:ℝ)/2 ≤ N*p*(1-p) := by
    have e : (N:ℝ)*p*(1-p) = j*((N:ℝ)-j)/N := by rw [hp]; field_simp
    rw [e,div_le_div_iff₀ (by norm_num) hN]
    nlinarith [mul_nonneg (sub_nonneg.mpr hj') (sub_nonneg.mpr hd)]
  have hσ2 : σ^2 = N*p*(1-p) := sq_sqrt (by linarith)
  have hσ0 : (7:ℝ)/10 ≤ σ := le_sqrt_of_sq_le (by linarith)
  have hv := chance_variance N p
  have hs := chance_sum N p
  rw [← hσ2,eNp] at hv
  have hc := chance_nonneg (N:=N) hp0 hp1
  -- far values
  have hfar : ∑ k ∈ (range (N+1)).filter (fun k : ℕ => ¬|(j:ℝ)-k| ≤ 2*σ), chance N p k ≤ 1/4 := by
    have h1 : ∑ k ∈ (range (N+1)).filter (fun k : ℕ => ¬|(j:ℝ)-k| ≤ 2*σ), (4*σ^2)*chance N p k ≤ σ^2 := by
      rw [← hv]
      refine le_trans (sum_le_sum fun k hk => ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset (fun k : ℕ => ¬|(j:ℝ)-k| ≤ 2*σ) _)
          fun k _ _ => mul_nonneg (sq_nonneg _) (hc k))
      refine mul_le_mul_of_nonneg_right ?_ (hc k)
      have := not_le.mp (mem_filter.mp hk).2
      rw [← sq_abs ((j:ℝ)-k)]
      nlinarith
    rw [← mul_sum] at h1
    have : 0 < σ^2 := by positivity
    nlinarith
  have hnear : (3:ℝ)/4 ≤ ∑ k ∈ (range (N+1)).filter (fun k : ℕ => |(j:ℝ)-k| ≤ 2*σ), chance N p k := by
    have := sum_filter_add_sum_filter_not (range (N+1)) (fun k : ℕ => |(j:ℝ)-k| ≤ 2*σ) (chance N p)
    linarith
  have hcard : (((range (N+1)).filter (fun k : ℕ => |(j:ℝ)-k| ≤ 2*σ)).card:ℝ) ≤ 4*σ+1 := by
    set A := (range (N+1)).filter (fun k : ℕ => |(j:ℝ)-k| ≤ 2*σ) with hA
    have hjA : j ∈ A := mem_filter.mpr ⟨mem_range.mpr (by omega),by simp; linarith⟩
    have hsub : A ⊆ Icc (A.min' ⟨j,hjA⟩) (A.max' ⟨j,hjA⟩) := fun k hk =>
      mem_Icc.mpr ⟨A.min'_le k hk,A.le_max' k hk⟩
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    have h2 := (mem_filter.mp (A.min'_mem ⟨j,hjA⟩)).2
    have h3 := (mem_filter.mp (A.max'_mem ⟨j,hjA⟩)).2
    have h4 : A.min' ⟨j,hjA⟩ ≤ A.max' ⟨j,hjA⟩ := A.min'_le _ (A.max'_mem _)
    have h5 : (A.card:ℝ) ≤ (A.max' ⟨j,hjA⟩:ℝ)+1-(A.min' ⟨j,hjA⟩:ℝ) := by
      have : A.card + A.min' ⟨j,hjA⟩ ≤ A.max' ⟨j,hjA⟩+1 := by omega
      have : (A.card:ℝ) + (A.min' ⟨j,hjA⟩:ℝ) ≤ (A.max' ⟨j,hjA⟩:ℝ)+1 := by exact_mod_cast this
      linarith
    linarith [(abs_le.mp h2).2,(abs_le.mp h3).1]
  have hup : ∑ k ∈ (range (N+1)).filter (fun k : ℕ => |(j:ℝ)-k| ≤ 2*σ), chance N p k ≤
      (4*σ+1)*chance N p j := by
    refine (sum_le_card_nsmul _ _ _ fun k hk => chance_mode hj hjN k
      (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hk).1))).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (hc j)
  have h6 := hnear.trans hup
  have h7 : (4*σ+1)*chance N p j ≤ 6*σ*chance N p j :=
    mul_le_mul_of_nonneg_right (by linarith) (hc j)
  linarith

#print axioms mode_low
end JointRanks.Degree
