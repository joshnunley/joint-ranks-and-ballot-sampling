import SampleLimits
import ScarceLower

/-! Theorem 3, part (i): few reads are no better than one ballot. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology Real JointRanks.Rare
variable {ι : Type} {l : Filter ι} {m T d : ι → ℕ}

/-- Theorem 3, part (i). -/
theorem few_reads_any (hm : Tendsto m l atTop) (hT : ∀ᶠ i in l, 1 ≤ T i) (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hN : Tendsto (fun i => (T i:ℝ)*(d i:ℝ)^2/√((m i:ℝ)*log (m i))) l (𝓝 0)) {S : ι → ℝ}
    (hS : ∀ᶠ i in l, drawCost (m i) (T i) (d i) ≤ S i ∧ S i ≤ earlyDraw (m i) (T i) (d i)) :
    Tendsto (fun i => S i/√((m i:ℝ)*(log (m i)/2))) l (𝓝 1) := by
  have hM := real_top hm
  have hg : Tendsto (fun i => log (m i:ℝ)/2) l atTop :=
    (tendsto_log_atTop.comp hM).atTop_div_const (by norm_num)
  have hm1 := hM.eventually (eventually_ge_atTop 1)
  refine ratio_one ?_ (fun c hc => ((draws_low hm hT hd hN hc).and hS).mono
    fun i h => h.1.trans h.2.1) fun c hc => ?_
  · filter_upwards [hm1,hg.eventually (eventually_gt_atTop 0)] with i h1 h2
    exact sqrt_pos.mpr (mul_pos (by linarith) h2)
  · refine upper_limit (B:=1) hg zero_le_one ?_ hc
    filter_upwards [hm1,hT,hd,hS] with i h1 h2 h3 h4
    have h0 : (0:ℝ) < m i := by linarith
    have hs : 0 < √(m i:ℝ) := sqrt_pos.mpr h0
    have hc : 0 < ⌈√(m i:ℝ)⌉₊ := Nat.ceil_pos.mpr hs
    refine h4.2.trans ((draw_harmonic (Nat.cast_pos.mp h0) h2 h3 hc).trans (add_le_add ?_ ?_))
    · exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (H_root h1) h0.le)
    · rw [one_mul,div_le_iff₀ (Nat.cast_pos.mpr hc)]
      calc (m i:ℝ) = √(m i:ℝ)*√(m i:ℝ) := (mul_self_sqrt h0.le).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hs.le

theorem few_reads (hm : Tendsto m l atTop) (hT : ∀ᶠ i in l, 1 ≤ T i) (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hN : Tendsto (fun i => (T i:ℝ)*(d i:ℝ)^2/√((m i:ℝ)*log (m i))) l (𝓝 0)) :
    Tendsto (fun i => drawCost (m i) (T i) (d i)/√((m i:ℝ)*(log (m i)/2))) l (𝓝 1) :=
  few_reads_any hm hT hd hN ((hm.eventually_gt_atTop 0).mono fun _ h => ⟨le_rfl,draw_early h⟩)

#print axioms JointRanks.Reading.few_reads
end JointRanks.Reading
