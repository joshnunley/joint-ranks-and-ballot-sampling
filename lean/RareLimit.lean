import RareBound
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The limit of the finite lower bound along any family of sizes. -/
noncomputable section
namespace JointRanks.Rare
open Finset Filter Topology Real JointRanks.Reading

theorem H_harmonic (h : ℕ) : H h = (harmonic h : ℝ) := by
  unfold H harmonic
  push_cast
  exact sum_congr rfl fun i _ => by rw [one_div]

theorem log_le_H (h : ℕ) : log ((h:ℝ)+1) ≤ H h := by
  rw [H_harmonic]; exact_mod_cast log_add_one_le_harmonic h

theorem H_le_log (h : ℕ) : H h ≤ 1 + log h := by
  rw [H_harmonic]; exact harmonic_le_one_add_log h

theorem one_le_H {h : ℕ} (hh : 0 < h) : 1 ≤ H h := by
  have := H_mono (show 1 ≤ h by omega)
  have e : H 1 = 1 := by simp [H]
  linarith

/-- Size of the group that hides the distinguished name. -/
def groupSize (m h : ℕ) : ℕ := ⌈√((m:ℝ)*H h)⌉₊

theorem group_ge (m h : ℕ) : √((m:ℝ)*H h) ≤ groupSize m h := Nat.le_ceil _

theorem group_sq (m h : ℕ) : (m:ℝ)*H h ≤ (groupSize m h:ℝ)^2 := by
  rw [← sq_sqrt (mul_nonneg (Nat.cast_nonneg m) (H_nonneg h))]
  exact pow_le_pow_left₀ (sqrt_nonneg _) (group_ge m h) 2

theorem group_root {m h : ℕ} (hh : 0 < h) : √(m:ℝ) ≤ groupSize m h :=
  (sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg m) (one_le_H hh))).trans (group_ge m h)

variable {ι : Type} {l : Filter ι} {m T h L : ι → ℕ}

theorem group_atTop (hm : Tendsto m l atTop) (hh : Tendsto h l atTop) :
    Tendsto (fun i => √((m i:ℝ)*H (h i))) l atTop := by
  have h1 : Tendsto (fun i => √((m i:ℕ):ℝ)) l atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  refine tendsto_atTop_mono' l ?_ h1
  filter_upwards [hh.eventually (eventually_gt_atTop 0)] with i hi
  exact sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_H hi))

theorem group_ratio (hm : Tendsto m l atTop) (hh : Tendsto h l atTop) :
    Tendsto (fun i => (groupSize (m i) (h i):ℝ)/√((m i:ℝ)*H (h i))) l (𝓝 1) :=
  (tendsto_nat_ceil_div_atTop (R:=ℝ)).comp (group_atTop hm hh)

theorem rare_asymptotic (lim : ∀ i, ∀ m, Asked (T i) m → Prop)
    (hl : ∀ᶠ i in l, lim i (m i) fun _ => ∅) (hm : Tendsto m l atTop) (hh : Tendsto h l atTop)
    (hL1 : ∀ᶠ i in l, 0 < L i) (hLm : ∀ᶠ i in l, L i ≤ m i) {θ κ ε : ι → ℝ} (hr : ∀ᶠ i in l, ∃ q : ℚ, (q:ℝ) = θ i)
    (h0 : ∀ᶠ i in l, 0 ≤ θ i) (ht : Tendsto θ l (𝓝 0)) (hκ : Tendsto κ l (𝓝 1))
    (he0 : ∀ᶠ i in l, 0 ≤ ε i) (he : Tendsto ε l (𝓝 0))
    (hL : Tendsto (fun i => (L i:ℝ)/m i) l (𝓝 0))
    (hKL : Tendsto (fun i => (groupSize (m i) (h i):ℝ)/L i) l (𝓝 0))
    (hcr : Tendsto (fun i => H (h i)*h i*m i/(groupSize (m i) (h i)*L i)) l (𝓝 0))
    (hyp : ∀ᶠ i in l, ∀ (o : ℕ) (hL : h i ≤ L i), m i = L i+o →
      Averaged (L i) (groupSize (m i) (h i)) (h i) (T i)
        (marking (θ i) (h i) (groupSize (m i) (h i))) (κ i) (ε i) (lim i (L i+o)) hL)
    {c : ℝ} (hc : c < 1) :
    ∀ᶠ i in l, c*√((m i:ℝ)*H (h i)) ≤ distortion (T i) (m i) (lim i (m i)) := by
  set K : ι → ℕ := fun i => groupSize (m i) (h i)
  have hm0 := hm.eventually (eventually_gt_atTop 0)
  have hh0 := hh.eventually (eventually_gt_atTop 0)
  have hKtop : Tendsto (fun i => (K i:ℝ)) l atTop :=
    tendsto_atTop_mono (fun i => group_ge _ _) (group_atTop hm hh)
  have hK0 := hKtop.eventually (eventually_gt_atTop 1)
  have hL0 : ∀ᶠ i in l, (0:ℝ) < L i := hL1.mono fun i h => Nat.cast_pos.mpr h
  have hhK : Tendsto (fun i => (h i:ℝ)/K i) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hcr
    filter_upwards [hm0,hh0,hK0,hL0,hLm] with i hm hh hK hL hLm
    have e1 : (1:ℝ) ≤ H (h i) := one_le_H hh
    have e2 : (L i:ℝ) ≤ m i := by exact_mod_cast hLm
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have : (h i:ℝ)*(K i*L i) ≤ (H (h i)*h i)*(K i*m i) := by gcongr; nlinarith [(Nat.cast_nonneg (h i) : (0:ℝ) ≤ h i)]
    calc _ ≤ _ := this
      _ = _ := by ring
  have hE : Tendsto (fun i => excess (m i) (L i) (K i) (h i) (κ i) (ε i)) l (𝓝 1) := by
    have t1 : Tendsto (fun i => (h i:ℝ)/K i/(1-1/K i)) l (𝓝 0) := by
      have h := hhK.div ((((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hKtop).const_sub (1:ℝ)))
        (by norm_num)
      rw [zero_div] at h
      exact h
    have t2 : Tendsto (fun i => H (h i)*h i*m i/(K i*L i)/(1-(K i:ℝ)/L i)) l (𝓝 0) := by
      have h := hcr.div (hKL.const_sub 1) (by norm_num)
      rw [zero_div] at h
      exact h
    have t3 := ((hκ.add (he.const_mul 2)).add t1).add t2
    rw [mul_zero,add_zero,add_zero,add_zero] at t3
    refine t3.congr' ?_
    filter_upwards [hK0,hL0,hKL.eventually (gt_mem_nhds zero_lt_one)] with i hK hL hlt
    have e1 : (K i:ℝ) ≠ 0 := by linarith
    have e2 : (L i:ℝ) ≠ 0 := hL.ne'
    have e3 : (K i:ℝ)-1 ≠ 0 := by linarith
    have e4 : (L i:ℝ)-K i ≠ 0 := by
      rw [div_lt_one hL] at hlt; linarith
    unfold excess
    congr 1
    · congr 1
      rw [one_sub_div e1,div_div_div_cancel_right₀ e1]
    · rw [one_sub_div e2]
      field_simp
  refine ratio_lower (m:=fun i => m i) (H':=fun i => H (h i)) (K':=fun i => K i) (h':=fun i => h i)
    (L':=fun i => L i) (θ:=θ) (E:=fun i => excess (m i) (L i) (K i) (h i) (κ i) (ε i))
    (D:=fun i => distortion (T i) (m i) (lim i (m i)))
    (hm0.mono fun i h => Nat.cast_pos.mpr h) (hh0.mono fun i h => H_pos h)
    (hK0.mono fun i h => by linarith) (group_ratio hm hh) hhK hL ht hE ?_ hc
  have hhL : ∀ᶠ i in l, h i + K i ≤ L i := by
    filter_upwards [hhK.eventually (gt_mem_nhds zero_lt_one),
      hKL.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),hK0,hL0] with i h1 h2 hK hL
    rw [div_lt_one (by linarith)] at h1
    rw [div_lt_iff₀ hL] at h2
    have : (h i:ℝ)+K i ≤ L i := by linarith
    exact_mod_cast this
  filter_upwards [hl,hh0,hhK.eventually (gt_mem_nhds zero_lt_one),hK0,hhL,hLm,hr,h0,
    ht.eventually (gt_mem_nhds zero_lt_one),hκ.eventually (lt_mem_nhds zero_lt_one),he0,hyp]
    with i hl hh hhK hK hhL hLm hr h0 h1 hκ he0 hyp
  rw [div_lt_one (by linarith)] at hhK
  have hhK : h i < K i := by exact_mod_cast hhK
  obtain ⟨o,ho⟩ := Nat.exists_eq_add_of_le hLm
  have hy := hyp o (by omega) ho
  have hsq := group_sq (m i) (h i)
  have hKi : groupSize (m i) (h i) = K i := rfl
  rw [hKi] at hy hsq
  rw [ho] at hl hsq ⊢
  exact rare_bound hl hh hhK hhL hsq hr h0 h1 hκ.le he0 hy

#print axioms JointRanks.Rare.rare_asymptotic
end JointRanks.Rare
