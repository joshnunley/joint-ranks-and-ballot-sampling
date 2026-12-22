import HideSize
import HideMix

/-! The chance that the favored name stands alone, and the size of its utility. -/
noncomputable section
namespace JointRanks.Hide
open Finset Filter Real
open JointRanks.Rare (log_pow_root H_le_log log_le_H)
open JointRanks.Reading (H)

theorem master_pow (C : ℝ) (n : ℕ) : ∀ᶠ m : ℕ in atTop, C ≤ log (m:ℝ) ∧ C*log (m:ℝ)^n ≤ √(m:ℝ) := by
  have h1 : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC : 0 < |C|+1 := by positivity
  have h3 := ((log_pow_root n).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/(|C|+1) by positivity))
  filter_upwards [h1.eventually_ge_atTop C,h3,eventually_gt_atTop 0] with m a b hm
  refine ⟨a,?_⟩
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  simp only [Function.comp] at b
  rw [div_lt_div_iff₀ hs hC] at b
  have := mul_le_mul_of_nonneg_right (show C ≤ |C|+1 by linarith [le_abs_self C])
    (pow_nonneg (log_natCast_nonneg m) n)
  linarith

theorem tail_harmonic (r b : ℕ) (hb : 0 < b) : log b - r ≤ ∑ p ∈ range b, 1/((r:ℝ)+p+1) ∧
    ∑ p ∈ range b, 1/((r:ℝ)+p+1) ≤ 1+log b := by
  constructor
  · have h1 : H (r+b) = H r+∑ p ∈ range b, 1/((r:ℝ)+p+1) := by
      unfold H; rw [sum_range_add]; push_cast; rfl
    have h2 : H r ≤ r := by
      unfold H
      calc _ ≤ ∑ _i ∈ range r, (1:ℝ) := sum_le_sum fun i _ => by
            rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) i]
        _ = _ := by simp
    have h3 := (log_le_H b).trans (Reading.H_mono (Nat.le_add_left b r))
    have h4 : log (b:ℝ) ≤ log ((b:ℝ)+1) :=
      log_le_log (Nat.cast_pos.mpr hb) (by linarith)
    linarith
  · refine le_trans (sum_le_sum fun p _ => ?_) (H_le_log b)
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) r])

variable {ι : Type} [Fintype ι] {z a w : ι → ℝ}

/-- Only the atom at zero survives a long run of gaps. -/
theorem atom_only (h : Pair z a w) {ρ : ℝ} (i₀ : ι) (hz : z i₀ = 0)
    (hfar : ∀ i, i ≠ i₀ → w i = 0 ∨ ρ ≤ z i) (k : ℕ) :
    w i₀ ≤ mom w z 0 k ∧ mom w z 0 k ≤ w i₀+exp (-(k*ρ)) := by
  classical
  have h1 : mom w z 0 k = w i₀+∑ i ∈ univ.erase i₀, w i*(1-z i)^k := by
    unfold mom
    rw [← add_sum_erase _ _ (mem_univ i₀)]
    simp [hz]
  have h0 (i) : 0 ≤ w i*(1-z i)^k := mul_nonneg (h.alt i) (pow_nonneg (by linarith [h.high i]) _)
  rw [h1]
  refine ⟨le_add_of_nonneg_right (sum_nonneg fun i _ => h0 i),add_le_add le_rfl ?_⟩
  calc _ ≤ ∑ i ∈ univ.erase i₀, w i*exp (-(k*ρ)) := sum_le_sum fun i hi => by
        rcases hfar i (ne_of_mem_erase hi) with h2 | h2
        · rw [h2]; simp
        · refine mul_le_mul_of_nonneg_left ?_ (h.alt i)
          calc (1-z i)^k ≤ exp (-ρ)^k := by
                refine pow_le_pow_left₀ (by linarith [h.high i]) ?_ k
                linarith [add_one_le_exp (-ρ)]
            _ = _ := by rw [← exp_nat_mul]; congr 1; ring
    _ = (∑ i ∈ univ.erase i₀, w i)*exp (-(k*ρ)) := by rw [sum_mul]
    _ ≤ 1*exp (-(k*ρ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        exact (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun i _ _ => h.alt i).trans h.most
    _ = _ := one_mul _

/-- The utility of the favored name against the target h = ℓ/(2s²). -/
theorem solo_bounds (h : Pair z a w) {r b K s : ℕ} {l δ : ℝ} (hb : 0 < b) (hK : 0 < K) (hs : 0 < s)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) (hl : 0 ≤ l) (hbK : (b:ℝ) ≤ δ/4*K) (hsK : 2*(s:ℝ)^2 ≤ δ/4*K)
    (hw1 : (1-δ/4)/(s:ℝ)^2 ≤ mom w z 0 (b-1)) (hw2 : mom w z 0 (b-1) ≤ (1+δ/4)/(s:ℝ)^2)
    (hw3 : 1/(2*(s:ℝ)^2) ≤ ∑ i, w i) (hb1 : (1-δ/4)*(l/2) ≤ log b-r)
    (hb2 : 1+log b ≤ (1+δ/4)*(l/2)) :
    K*favored b K z w 0 (b-1) ≤ 2 ∧
      (1-δ)*(l/(2*(s:ℝ)^2)) ≤ K*solo r b (favored b K z w 0 (b-1)) ∧
      K*solo r b (favored b K z w 0 (b-1)) ≤ (1+δ)*(l/(2*(s:ℝ)^2)) := by
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hs' : (0:ℝ) < (s:ℝ)^2 := by positivity
  set β := mom w z 0 (b-1) with hβ
  have hw0 : 0 < ∑ i, w i := lt_of_lt_of_le (by positivity) hw3
  set ζ := (1-b/K)+1/(K*∑ i, w i) with hζ
  have h1 : (K:ℝ)*favored b K z w 0 (b-1) = β*ζ := by
    rw [favored_alone hb hK',← mul_div_assoc,mul_div_cancel_left₀ _ hK'.ne']
  have z1 : 1-δ/4 ≤ ζ := by
    have h2 : (b:ℝ)/K ≤ δ/4 := (div_le_iff₀ hK').mpr hbK
    have h3 : 0 ≤ 1/(K*∑ i, w i) := by positivity
    linarith
  have z2 : ζ ≤ 1+δ/4 := by
    have h2 : 0 ≤ (b:ℝ)/K := by positivity
    have h3 : 1/(K*∑ i, w i) ≤ δ/4 := by
      rw [div_le_iff₀ (by positivity)]
      calc (1:ℝ) = 2*(s:ℝ)^2*(1/(2*(s:ℝ)^2)) := by field_simp
        _ ≤ δ/4*K*∑ i, w i := by gcongr
        _ = _ := by ring
    linarith
  have hβ1 : β ≤ 1 := by
    refine le_trans (sum_le_sum fun i _ => ?_) h.most
    rw [pow_zero,one_mul]
    exact mul_le_of_le_one_right (h.alt i)
      (pow_le_one₀ (by linarith [h.high i]) (by linarith [h.low i]))
  have hβ0 : 0 ≤ β := mom_nonneg h.low h.high h.alt _ _
  have hζ0 : 0 ≤ ζ := by linarith
  obtain ⟨t1,t2⟩ := tail_harmonic r b hb
  set S := ∑ p ∈ range b, 1/((r:ℝ)+p+1) with hS
  have h4 : (K:ℝ)*solo r b (favored b K z w 0 (b-1)) = β*ζ*S := by
    unfold solo; rw [← mul_assoc,h1]
  have c1 : 0 ≤ 1-δ/4 := by linarith
  refine ⟨?_,?_,?_⟩
  · rw [h1]
    calc _ ≤ 1*(1+δ/4) := mul_le_mul hβ1 z2 hζ0 zero_le_one
      _ ≤ 2 := by linarith
  · rw [h4]
    calc (1-δ)*(l/(2*(s:ℝ)^2)) ≤ (1-δ/4)^3*(l/(2*(s:ℝ)^2)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [pow_pos hδ 2,pow_pos hδ 3]
      _ = (1-δ/4)/(s:ℝ)^2*(1-δ/4)*((1-δ/4)*(l/2)) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · rw [h4]
    have hS0 : 0 ≤ S := sum_nonneg fun p _ => by positivity
    calc _ ≤ (1+δ/4)/(s:ℝ)^2*(1+δ/4)*((1+δ/4)*(l/2)) := by gcongr; linarith
      _ = (1+δ/4)^3*(l/(2*(s:ℝ)^2)) := by field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          nlinarith [pow_pos hδ 2,pow_pos hδ 3]

#print axioms JointRanks.Hide.solo_bounds
end JointRanks.Hide
