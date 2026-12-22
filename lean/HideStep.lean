import HideBeta

/-! One list, one pair of measures and one block length give elections of every large size. -/
noncomputable section
namespace JointRanks.Hide
open Finset Filter Real JointRanks.Rare
open JointRanks.Rankings (later gain later_nonneg)
variable {r : ℕ} {x : Fin r → ℝ} {y : ℝ}

/-- The size of the hidden group for order s. -/
def groupSize (m s : ℕ) (x : Fin r → ℝ) (y : ℝ) : ℕ :=
  hidden y (log m/(2*(s:ℝ)^2)) (scale m x y (log m/(2*(s:ℝ)^2)))

/-- The value of the list at the argument h/4. -/
def worthOf (x : Fin r → ℝ) (y h : ℝ) : ℝ := gain x-Rankings.cost x+y*h*(1-∑ i, x i-y)

/-- What the pair must satisfy. -/
structure Fine (m b d s r : ℕ) (δ : ℝ) {ι : Type} [Fintype ι] (z a w : ι → ℝ) : Prop where
  pair : Pair z a w
  order : 0 < s
  block : 0 < b
  upper : (b:ℝ)*log m^2 ≤ √m
  lower : (1-δ/4)*(log m/2) ≤ log b-r
  reads : (d:ℝ) ≤ log m
  alone : (1-δ/4)/(s:ℝ)^2 ≤ mom w z 0 (b-1)
  only : mom w z 0 (b-1) ≤ (1+δ/4)/(s:ℝ)^2
  mass : 1/(2*(s:ℝ)^2) ≤ ∑ i, w i

theorem pair_step (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) (hs : ∑ i, x i+y ≤ 1) {h₀ δ : ℝ} (h0 : 0 < h₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) : ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ (b d s : ℕ) (ι : Type)
      [Fintype ι] (z a w : ι → ℝ), h₀ ≤ log m/(2*(s:ℝ)^2) → Fine m b d s r δ z a w →
      c*(√(m*log m)/s) ≤ groupSize m s x y ∧ d < groupSize m s x y ∧
      (b:ℝ) ≤ δ*groupSize m s x y ∧ (b:ℝ) < groupSize m s x y ∧
      ∃ (k : Fin r → ℕ) (L o : ℕ) (A : Finset (Fin L)) (W : ℝ), L = ⌊(m:ℝ)/log m⌋₊ ∧
        2*b ≤ L ∧ A.card = groupSize m s x y ∧
        Nonempty (Cand k L o ≃ Fin m) ∧
        Room r L o b k (flagged b (groupSize m s x y) z a w) (favored b (groupSize m s x y) z w) A ∧
        0 < W ∧ (∀ η : ℝ, 0 ≤ η → η ≤ 1 → Cap r L o b k A x y
          (favored b (groupSize m s x y) z w 0 (b-1)) ((1+η)/A.card) W) ∧
        (1-δ)/(1+5*δ)*(2*√(m*max 0 (worthOf x y (log m/(2*(s:ℝ)^2))))) ≤
          (gain x + y*A.card*solo r b (favored b (groupSize m s x y) z w 0 (b-1)))/W := by
  obtain ⟨c,hc,hC⟩ := sizes_large hx hy hs h0 (δ:=δ/4) (by positivity)
  refine ⟨c/√2,by positivity,?_⟩
  filter_upwards [hC,master_pow (8/δ) 2,master_pow (2/(δ*(c*√h₀))*(2/h₀)) 2,
    master_pow 1 2,eventually_gt_atTop 0]
    with m hC ⟨a1,b1⟩ ⟨a2,b2⟩ ⟨a3,b3⟩ hm b d s ι _ z a w hh hF
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hl : 0 < log (m:ℝ) := by linarith
  have hs0 := hF.order
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs0
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs0
  obtain ⟨h,hhd⟩ : ∃ h, h = log m/(2*(s:ℝ)^2) := ⟨_,rfl⟩
  have hgs : groupSize m s x y = hidden y h (scale m x y h) := by rw [hhd]; rfl
  rw [← hhd] at hh ⊢
  have hh0 : 0 < h := h0.trans_le hh
  have hhl : h ≤ log m := by
    rw [hhd]; exact div_le_self hl.le (by nlinarith)
  obtain ⟨hS,hσ,hσm,hK⟩ := hC h b d hh hhl hF.upper hF.reads
  set σ := scale m x y h
  set K := groupSize m s x y with hKd
  rw [← hgs] at hK
  have hSm : (b:ℝ) ≤ δ/4*K := by rw [hgs]; exact hS.small
  have hSr : d < K := by rw [hgs]; exact hS.reads
  have hK0 : 0 < K := by omega
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK0
  have hsK : 2*(s:ℝ)^2 ≤ δ/4*K := by
    have h1 : 2*(s:ℝ)^2 ≤ log m/h₀ := by
      rw [le_div_iff₀ h0]
      rw [hhd,le_div_iff₀ (by positivity)] at hh
      linarith
    have h2 : c*√h₀*√m ≤ K := by
      refine le_trans ?_ hK
      rw [mul_assoc,← sqrt_mul h0.le,mul_comm h₀]
      gcongr
    have h3 : 2/(δ*(c*√h₀))*(2/h₀)*log m ≤ √m := by
      refine le_trans ?_ b2
      have : log (m:ℝ) ≤ log (m:ℝ)^2 := by nlinarith
      gcongr
    have hsh : 0 < √h₀ := sqrt_pos.mpr h0
    calc _ ≤ log m/h₀ := h1
      _ = δ/4*(c*√h₀*(2/(δ*(c*√h₀))*(2/h₀)*log m)) := by field_simp; ring
      _ ≤ δ/4*(c*√h₀*√m) := by gcongr
      _ ≤ _ := by gcongr
  have hbm : 1+log (b:ℝ) ≤ (1+δ/4)*(log m/2) := by
    have hb0 : (0:ℝ) < b := Nat.cast_pos.mpr hF.block
    have h1 : (b:ℝ) ≤ √m := by
      refine le_trans (le_mul_of_one_le_right hb0.le ?_) hF.upper
      nlinarith
    have h2 : log (b:ℝ) ≤ log m/2 := (log_le_log hb0 h1).trans_eq (log_sqrt hm'.le)
    have h3 : 1 ≤ δ/4*(log m/2) := by
      rw [div_le_iff₀ hδ] at a1; linarith
    linarith
  obtain ⟨u1,u2,u3⟩ := solo_bounds (r:=r) hF.pair hF.block hK0 hs0 hδ hδ1 hl.le hSm hsK hF.alone hF.only
    hF.mass hF.lower hbm
  rw [← hhd] at u2 u3
  have hbK : (b:ℝ) < K := by
    have : δ/4*K < 1*K := by gcongr; linarith
    linarith
  have hflags := pair_flags hF.pair hF.block hbK
  have hS' : Sizes m ⌊(m:ℝ)/log m⌋₊ b d x y h σ δ := by
    have hd4 : δ/4 ≤ δ := by linarith
    refine ⟨hS.few.trans ?_,hS.half,hS.block,hS.small.trans ?_,hS.reads,hS.short.trans ?_,
      hS.draws.trans ?_,hS.wide.trans ?_⟩ <;> gcongr
  obtain ⟨o,A,hA,he,hR,hcap⟩ := count_step hm hδ hδ1 hx hy hs hh0 hσ hσm hS' hF.block hflags
    (by rw [← hgs]; exact u1) (by rw [← hgs]; exact u2) (by rw [← hgs]; exact u3)
  refine ⟨?_,hSr,hSm.trans (by gcongr; linarith),hbK,groups x y h σ,_,o,A,(1+5*δ)/σ,rfl,hS'.block,
    by rw [hA,hgs],he,hR,by positivity,hcap,?_⟩
  · refine le_trans (le_of_eq ?_) hK
    have e1 : √((m:ℝ)*h) = √(m*log m)/(√2*s) := by
      have e2 : √(2*(s:ℝ)^2) = √2*s := by rw [sqrt_mul (by norm_num),sqrt_sq hs'.le]
      rw [hhd,← mul_div_assoc,sqrt_div (by positivity),e2]
    rw [e1]; field_simp
  · rw [hA,← hgs,le_div_iff₀ (by positivity)]
    have h5 : max 0 (worthOf x y h) ≤ gain x-Rankings.cost x+y*h*(1-∑ i, x i-y) ∨
        max 0 (worthOf x y h) = 0 := by
      rcases le_total (worthOf x y h) 0 with h | h
      · exact .inr (max_eq_left h)
      · exact .inl (max_eq_right h).le
    have hg : 0 ≤ gain x := sum_nonneg fun i _ => div_nonneg (hx i) (by positivity)
    have h6 : 2*√(m*max 0 (worthOf x y h)) ≤ σ*(gain x+y*h) := by
      rcases h5 with h5 | h5
      · exact worth_square hx hy hh0 hσ hσm (le_max_left _ _) h5
      · rw [h5,mul_zero,sqrt_zero,mul_zero]; positivity
    have h7 : (1-δ)*(gain x+y*h) ≤
        gain x+y*K*solo r b (favored b K z w 0 (b-1)) := by
      have := mul_le_mul_of_nonneg_left u2 hy.le
      nlinarith
    calc _ = (1-δ)*(2*√(m*max 0 (worthOf x y h)))/σ := by field_simp
      _ ≤ (1-δ)*(σ*(gain x+y*h))/σ := by
        have : 0 ≤ 1-δ := by linarith
        gcongr
      _ = (1-δ)*(gain x+y*h) := by field_simp
      _ ≤ _ := h7

#print axioms pair_step
end JointRanks.Hide
