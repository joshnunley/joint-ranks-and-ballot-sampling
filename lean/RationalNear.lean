import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Algebra.Rat

/-! A nonnegative real vector is a limit of nonnegative rational vectors that satisfy the
same linear equations with rational coefficients. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology
variable {I : Type} [Fintype I]

theorem rational_seq (r : ℝ) : ∃ q : ℕ → ℚ, Tendsto (fun N => (q N:ℝ)) atTop (𝓝 r) := by
  have h (N : ℕ) : ∃ q : ℚ, r < q ∧ (q:ℝ) < r+1/((N:ℝ)+1) :=
    exists_rat_btwn (by have : (0:ℝ) < 1/((N:ℝ)+1) := by positivity
                        linarith)
  choose q h1 h2 using h
  refine ⟨q,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun N => (h1 N).le)
    fun N => (h2 N).le⟩
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add r

/-- Rational approximations that keep every rational equation. -/
theorem rational_near (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) : ∃ y : ℕ → I → ℚ,
    (∀ N i, 0 ≤ y N i) ∧ (∀ i, Tendsto (fun N => (y N i:ℝ)) atTop (𝓝 (x i))) ∧
      ∀ N (c : I → ℚ), ∑ i, (c i:ℝ)*x i = 0 → ∑ i, c i*y N i = 0 := by
  classical
  let W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range x)
  have hW : FiniteDimensional ℚ W := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ W
  let v (i : I) : W := ⟨x i,Submodule.subset_span ⟨i,rfl⟩⟩
  have hv (i) : x i = ∑ k, (b.repr (v i) k:ℝ)*(b k:ℝ) := by
    have h := congrArg (Subtype.val) (b.sum_repr (v i))
    rw [Submodule.coe_sum] at h
    rw [show x i = (v i:ℝ) from rfl,← h]
    refine sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul,Rat.smul_def]
  choose q hq using fun k => rational_seq (b k:ℝ)
  let y (N : ℕ) (i : I) : ℚ := ∑ k, b.repr (v i) k*q k N
  have hy (i) : Tendsto (fun N => (y N i:ℝ)) atTop (𝓝 (x i)) := by
    rw [hv i]
    simp only [y,Rat.cast_sum,Rat.cast_mul]
    exact tendsto_finsetSum _ fun k _ => (hq k).const_mul _
  have h0 : ∀ᶠ N in atTop, ∀ i, 0 ≤ y N i := by
    refine eventually_all.mpr fun i => ?_
    rcases (hx i).eq_or_lt with h | h
    · have h1 : v i = 0 := Subtype.ext h.symm
      refine Eventually.of_forall fun N => le_of_eq ?_
      simp only [y,h1,map_zero,Finsupp.coe_zero,Pi.zero_apply,zero_mul,sum_const_zero]
    · filter_upwards [(hy i).eventually_const_lt h] with N hN
      exact_mod_cast hN.le
  obtain ⟨N₀,hN⟩ := eventually_atTop.mp h0
  refine ⟨fun N => y (N+N₀),fun N i => hN _ (by omega) i,
    fun i => (hy i).comp (tendsto_add_atTop_nat N₀),fun N c hc => ?_⟩
  have h1 : ∑ i, c i • v i = 0 := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) hc
    rw [Submodule.coe_smul,Rat.smul_def]
  have h2 (k) : ∑ i, c i*b.repr (v i) k = 0 := by
    have h := congrArg (fun w => b.repr w k) h1
    simpa only [map_sum,map_smul,Finsupp.coe_finsetSum,Finset.sum_apply,Finsupp.coe_smul,
      Pi.smul_apply,smul_eq_mul,map_zero,Finsupp.coe_zero,Pi.zero_apply] using h
  simp only [y,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  simp only [← mul_assoc]
  rw [← sum_mul,h2,zero_mul]

#print axioms JointRanks.Reading.rational_near
end JointRanks.Reading
