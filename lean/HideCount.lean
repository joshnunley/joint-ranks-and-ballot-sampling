import HideWelfare

/-! The sizes of the groups. All columns of the utilities have nearly the same total
when each group has a size proportional to the utility that it collects. -/
noncomputable section
namespace JointRanks.Hide
open Finset JointRanks.Reading JointRanks.Rare
open JointRanks.Rankings (later gain later_nonneg)
variable {r : ℕ} {x : Fin r → ℝ} {y h σ δ : ℝ}

/-- Total weight of the best group sizes. -/
def load (x : Fin r → ℝ) (y h : ℝ) : ℝ := Rankings.cost x + (∑ i, x i + y)*(y*h)

def groups (x : Fin r → ℝ) (y h σ : ℝ) (i : Fin r) : ℕ := ⌈σ*(later x i+y*h)⌉₊
def hidden (y h σ : ℝ) : ℕ := ⌈σ*(y*h)⌉₊

/-- What the sizes must satisfy. -/
structure Sizes (m L b d : ℕ) (x : Fin r → ℝ) (y h σ δ : ℝ) : Prop where
  few : (∑ i, groups x y h σ i:ℝ) + L ≤ δ*m
  half : 2*hidden y h σ ≤ L
  block : 2*b ≤ L
  small : (b:ℝ) ≤ δ*hidden y h σ
  reads : d < hidden y h σ
  short : 4*(b:ℝ)*σ ≤ δ*L
  draws : σ ≤ δ*m
  wide : 2 ≤ δ*(σ*(y*h))

theorem load_total (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) (hs : ∑ i, x i+y ≤ 1) (hh : 0 ≤ h) (hσ : 0 ≤ σ) :
    ∑ i, groups x y h σ i*x i + hidden y h σ*y ≤ σ*load x y h+1 := by
  have h1 (i : Fin r) : (groups x y h σ i:ℝ)*x i ≤ σ*(x i*later x i)+x i*(σ*(y*h))+x i := by
    have := Nat.ceil_lt_add_one (a:=σ*(later x i+y*h))
      (mul_nonneg hσ (add_nonneg (later_nonneg hx i) (mul_nonneg hy hh)))
    have h2 := mul_le_mul_of_nonneg_right this.le (hx i)
    refine h2.trans_eq ?_
    ring
  have h3 : (hidden y h σ:ℝ)*y ≤ y*(σ*(y*h))+y := by
    have := Nat.ceil_lt_add_one (a:=σ*(y*h)) (mul_nonneg hσ (mul_nonneg hy hh))
    have h2 := mul_le_mul_of_nonneg_right this.le hy
    refine h2.trans_eq ?_
    ring
  calc _ ≤ ∑ i, (σ*(x i*later x i)+x i*(σ*(y*h))+x i) + (y*(σ*(y*h))+y) :=
        add_le_add (sum_le_sum fun i _ => h1 i) h3
    _ = σ*load x y h+(∑ i, x i+y) := by
        rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul]
        unfold load Rankings.cost; ring
    _ ≤ _ := by linarith

theorem count_step {m L b d : ℕ} {P α : ℕ → ℕ → ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδ1 : δ ≤ 1/10)
    (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) (hs : ∑ i, x i+y ≤ 1) (hh : 0 < h) (hσ : 0 < σ)
    (hσm : σ^2*load x y h = m) (hS : Sizes m L b d x y h σ δ) (hb : 0 < b) (hP : Flags b P α)
    (hα : hidden y h σ*α 0 (b-1) ≤ 2)
    (hh1 : (1-δ)*h ≤ hidden y h σ*solo r b (α 0 (b-1)))
    (hh2 : hidden y h σ*solo r b (α 0 (b-1)) ≤ (1+δ)*h) :
    ∃ (o : ℕ) (A : Finset (Fin L)), A.card = hidden y h σ ∧
      Nonempty (Cand (groups x y h σ) L o ≃ Fin m) ∧ Room r L o b (groups x y h σ) P α A ∧
      ∀ η : ℝ, 0 ≤ η → η ≤ 1 →
        Cap r L o b (groups x y h σ) A x y (α 0 (b-1)) ((1+η)/A.card) ((1+5*δ)/σ) := by
  classical
  set K := hidden y h σ with hK
  set k := groups x y h σ with hk
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hyh : 0 < y*h := mul_pos hy hh
  have hKσ : σ*(y*h) ≤ K := Nat.le_ceil _
  have hkσ (i) : σ*(later x i+y*h) ≤ k i := Nat.le_ceil _
  have hk0 (i) : 0 < k i := Nat.ceil_pos.mpr
    (mul_pos hσ (add_pos_of_nonneg_of_pos (later_nonneg hx i) hyh))
  have hK0 : 0 < K := Nat.ceil_pos.mpr (mul_pos hσ hyh)
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK0
  have hfew : ∑ i, k i + L < m := by
    have h1 := hS.few
    have h2 : ((∑ i, k i + L:ℕ):ℝ) < m := by push_cast; nlinarith
    exact_mod_cast h2
  obtain ⟨o,ho⟩ := Nat.exists_eq_add_of_lt hfew
  have hKL : K ≤ L := by have := hS.half; omega
  obtain ⟨A,_,hA⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin L))) (n:=K) (by simpa using hKL)
  have hAc : (Aᶜ).card = L-K := by rw [card_compl,Fintype.card_fin,hA]
  have hbK : b < K := by
    have h1 := hS.small
    have : (b:ℝ) < K := by nlinarith
    exact_mod_cast this
  have hR : Room r L (o+1) b k P α A := {
    groups := hk0
    pool := by have := hS.block; omega
    out := Nat.succ_pos o
    hidden := by rw [hA]; exact hbK
    fillers := by rw [hAc]; have h1 := hS.half; have h2 := hS.block; omega
    flags := hP
    block := hb }
  refine ⟨o+1,A,hA,?_,hR,fun η hη hη1 => ?_⟩
  · refine ⟨Fintype.equivFinOfCardEq ?_⟩
    simp only [Cand,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin]
    omega
  set D : ℝ := ((r+b+(o+1):ℕ):ℝ) with hD
  have hD1 : (1-δ)*m ≤ D := by
    have h1 := hS.few
    have h2 : (m:ℝ) = ((∑ i, k i + L + o + 1:ℕ):ℝ) := by rw [← ho]
    have h3 : (0:ℝ) ≤ (r:ℝ)+b := by positivity
    rw [hD]
    push_cast at h2 ⊢
    linarith
  have hD0 : 0 < D := lt_of_lt_of_le (by nlinarith) hD1
  set M := total k A x y with hM
  have hM0 : 0 ≤ M := add_nonneg (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx i))
    (mul_nonneg (Nat.cast_nonneg _) hy.le)
  have hMσ : M ≤ m/σ+1 := by
    have h1 := load_total hx hy.le hs hh.le hσ.le
    have h2 : σ*load x y h = m/σ := by rw [← hσm]; field_simp
    rw [h2] at h1
    rw [hM]; unfold total; rw [hA]; exact h1
  have hW : M/D ≤ (1+3*δ)/σ := by
    rw [div_le_div_iff₀ hD0 hσ]
    have h1 : M*σ ≤ m+σ := by
      calc _ ≤ (m/σ+1)*σ := mul_le_mul_of_nonneg_right hMσ hσ.le
        _ = _ := by field_simp
    have h2 := hS.draws
    have h3 : (1+3*δ)*((1-δ)*m) ≤ (1+3*δ)*D := mul_le_mul_of_nonneg_left hD1 (by positivity)
    have h4 : (1+δ)*(m:ℝ) ≤ (1+3*δ)*((1-δ)*m) := by
      have : 0 ≤ δ*(1-3*δ)*m := by
        have : 0 ≤ 1-3*δ := by linarith
        positivity
      nlinarith
    linarith
  have hW2 : M/D ≤ 2/σ := hW.trans (div_le_div_of_nonneg_right (by linarith) hσ.le)
  have hMD : 0 ≤ M/D := div_nonneg hM0 hD0.le
  have hq0 : 0 ≤ α 0 (b-1) := hP.apos 0 (b-1) (by omega)
  refine ⟨?_,?_,fun i => ?_⟩
  · have h1 : (L:ℝ)/2 ≤ (Aᶜ).card := by
      rw [hAc,Nat.cast_sub hKL]
      have : (2*K:ℝ) ≤ L := by exact_mod_cast hS.half
      linarith
    have hL0 : (0:ℝ) < L := by
      have h2 : (2*K:ℝ) ≤ L := by exact_mod_cast hS.half
      linarith
    have h2 : y*A.card*(α 0 (b-1)*b/(Aᶜ).card) ≤ δ/σ := by
      rw [hA]
      calc _ = y*(K*α 0 (b-1))*(b/(Aᶜ).card) := by ring
        _ ≤ 1*2*(b/(L/2)) := by
          have hy1 : y ≤ 1 := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hx i]
          have h3 : 0 ≤ (K:ℝ)*α 0 (b-1) := mul_nonneg hK'.le hq0
          gcongr
        _ = 4*b/L := by ring
        _ ≤ _ := by
          rw [div_le_div_iff₀ hL0 hσ]; exact hS.short
    calc _ ≤ (1+3*δ)/σ+δ/σ := add_le_add hW h2
      _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hσ.le
  · have h1 : y*solo r b (α 0 (b-1)) ≤ (1+δ)/σ := by
      have h2 : solo r b (α 0 (b-1)) ≤ (1+δ)*h/K := by rw [le_div_iff₀ hK']; linarith
      calc _ ≤ y*((1+δ)*h/K) := mul_le_mul_of_nonneg_left h2 hy.le
        _ = (1+δ)*(y*h/K) := by ring
        _ ≤ (1+δ)*(1/σ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hK' hσ]; linarith
        _ = _ := by ring
    have h3 : M*(b*((1+η)/A.card)/D) ≤ 4*δ/σ := by
      rw [hA]
      have h4 : b*((1+η)/K) ≤ 2*δ := by
        rw [← mul_div_assoc,div_le_iff₀ hK']
        have := hS.small
        have : (b:ℝ)*(1+η) ≤ δ*K*2 := by gcongr; linarith
        linarith
      calc _ = M/D*(b*((1+η)/K)) := by ring
        _ ≤ 2/σ*(2*δ) := by gcongr
        _ = _ := by ring
    calc _ ≤ (1+δ)/σ+4*δ/σ := add_le_add h1 h3
      _ = _ := by ring
  · have hki : (0:ℝ) < k i := Nat.cast_pos.mpr (hk0 i)
    rw [div_le_iff₀ hki,hA]
    have h1 : later x i+y*K*solo r b (α 0 (b-1)) ≤ (1+δ)*(k i/σ) := by
      have h2 : later x i+y*h ≤ k i/σ := by rw [le_div_iff₀ hσ]; linarith [hkσ i]
      have h3 := mul_le_mul_of_nonneg_left hh2 hy.le
      have h4 : later x i ≤ (1+δ)*later x i := by nlinarith [later_nonneg hx i]
      calc _ ≤ (1+δ)*(later x i+y*h) := by nlinarith
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : M/D ≤ δ*(k i/σ) := by
      refine hW2.trans ?_
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right (hS.wide.trans (mul_le_mul_of_nonneg_left ?_ hδ.le)) hσ.le
      refine le_trans ?_ (hkσ i)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (later_nonneg hx i)) hσ.le
    calc _ ≤ (1+δ)*(k i/σ)+δ*(k i/σ) := add_le_add h1 h5
      _ ≤ (1+5*δ)*(k i/σ) := by
        have : 0 ≤ δ*(k i/σ) := by positivity
        linarith
      _ = _ := by ring

/-- The square inequality that produces the constant 2√V. -/
theorem worth_square (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) (hh : 0 < h) (hσ : 0 < σ) {m : ℝ}
    (hσm : σ^2*load x y h = m) {v : ℝ} (hv0 : 0 ≤ v)
    (hv : v ≤ gain x-Rankings.cost x+y*h*(1-∑ i, x i-y)) :
    2*√(m*v) ≤ σ*(gain x+y*h) := by
  have hc : 0 ≤ Rankings.cost x := sum_nonneg fun i _ => mul_nonneg (hx i) (later_nonneg hx i)
  have hX : 0 ≤ ∑ i, x i := sum_nonneg fun i _ => hx i
  have hQ : 0 ≤ load x y h := add_nonneg hc (by positivity)
  have hg : 0 ≤ gain x := sum_nonneg fun i _ => div_nonneg (hx i) (by positivity)
  have h1 : v ≤ (gain x+y*h)-load x y h := by unfold load; linarith
  have h2 : 4*(load x y h*v) ≤ (gain x+y*h)^2 := by
    have := mul_le_mul_of_nonneg_left h1 hQ
    nlinarith [sq_nonneg (gain x+y*h-2*load x y h)]
  rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm,
    ← Real.sqrt_mul (by norm_num)]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [← hσm,mul_pow]
  calc _ = σ^2*(4*(load x y h*v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

#print axioms count_step
#print axioms worth_square
end JointRanks.Hide
