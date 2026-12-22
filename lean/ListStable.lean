import Templates
import ValueExact

/-! The loss of a list against the constant C, step by step. A list with almost no loss is
close to the optimal list at every fixed position. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real Filter Topology JointRanks.Stationary

/-- Coefficient of the quadratic loss at rank n+1. -/
def curve (n : ℕ) : ℝ := 1/((n:ℝ)+1)-Stationary.rate (n+1)

theorem curve_pos (n : ℕ) : 0 < curve n := by
  have h := rate_small (n+1)
  have h0 := rate_pos (n+1)
  push_cast at h
  unfold curve
  rw [sub_pos,lt_div_iff₀ (by positivity)]
  nlinarith

theorem square_loss (n : ℕ) (y z : ℝ) : Stationary.rate n*z^2-y*(z-y)/((n:ℝ)+1)-
    Stationary.rate (n+1)*(z-y)^2 = curve n*(y-x (n+1)/left n*z)^2 := by
  have g0 := gap_pos n
  have g1 := gap_anti n
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hq : 0 < 2*gap n-gap (n+1) := by linarith
  have hx : x (n+1) = ((n:ℝ)+1)*(gap n-gap (n+1)) := by
    have h := gap_step n
    rw [div_eq_iff hn.ne'] at h
    linarith
  have hl : left n = ((n:ℝ)+1)*(2*gap n-gap (n+1)) := by rw [left_split,hx]; ring
  have hr : Stationary.rate (n+1) = gap (n+1)/(2*(((n:ℝ)+1)*gap n)) := by
    rw [Stationary.rate,left_gap]
  have hr0 : Stationary.rate n = gap n/(2*(((n:ℝ)+1)*(2*gap n-gap (n+1)))) := by
    rw [Stationary.rate,hl]
  obtain ⟨q,hqd⟩ : ∃ q, q = 2*gap n-gap (n+1) := ⟨_,rfl⟩
  have hb : gap (n+1) = 2*gap n-q := by linarith
  rw [← hqd] at hq hr0 hl
  unfold curve
  rw [hr,hr0,hx,hl,hb]
  field_simp
  ring

/-- Loss of one position: value before it, minus what it earns and the value after it. -/
def loss (t : ℝ) (n : ℕ) (z y s : ℝ) : ℝ :=
  Stationary.rate n*(max z 0)^2/t-s*(z-y)/((n:ℝ)+1)-Stationary.rate (n+1)*(max (z-y) 0)^2/t

variable {t : ℝ}

theorem loss_split (ht : 0 < t) (n : ℕ) {z y : ℝ} (s : ℝ) (hy : 0 ≤ y) (h : y < z) : loss t n z y s =
    curve n*(y-x (n+1)/left n*z)^2/t+(y/t-s)*(z-y)/((n:ℝ)+1) := by
  rw [← square_loss,loss,max_eq_left (by linarith),max_eq_left (by linarith)]
  field_simp
  ring

/-- The loss at scale one. -/
theorem loss_scale (ht : 0 < t) (n : ℕ) (z y s : ℝ) : loss 1 n z y (t*s) = t*loss t n z y s := by
  unfold loss
  field_simp

theorem loss_low (n : ℕ) {z y s : ℝ} (hs : 0 ≤ s) (h : z ≤ y) :
    Stationary.rate n*(max z 0)^2/t ≤ loss t n z y s := by
  rw [loss,max_eq_right (a:=z-y) (by linarith)]
  have h1 : s*(z-y)/((n:ℝ)+1) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hs (by linarith)) (by positivity)
  have h2 : Stationary.rate (n+1)*(0:ℝ)^2/t = 0 := by simp
  linarith

theorem loss_nonneg (ht : 0 < t) (n : ℕ) {z y s : ℝ} (hs : 0 ≤ s) (hsy : t*s ≤ y) :
    0 ≤ loss t n z y s := by
  rcases le_or_gt z y with h | h
  · exact le_trans (by have := rate_pos n; positivity) (loss_low n hs h)
  · rw [loss_split ht n s ((mul_nonneg ht.le hs).trans hsy) h]
    have h1 := curve_pos n
    have h2 : 0 ≤ y/t-s := by rw [sub_nonneg,le_div_iff₀' ht]; exact hsy
    have h3 : 0 ≤ z-y := by linarith
    positivity

/-- What is left of the unit mass after n positions. -/
def rest (y : ℕ → ℝ) (n : ℕ) : ℝ := 1-∑ i ∈ range n, y i

theorem rest_succ (y : ℕ → ℝ) (n : ℕ) : rest y (n+1) = rest y n-y n := by
  unfold rest; rw [sum_range_succ]; ring

/-- The sum of the losses. -/
theorem loss_sum (t : ℝ) (y s : ℕ → ℝ) (n : ℕ) : ∑ j ∈ range n, loss t j (rest y j) (y j) (s j) =
    V 0/t-∑ j ∈ range n, s j*rest y (j+1)/((j:ℝ)+1)-Stationary.rate n*(max (rest y n) 0)^2/t := by
  induction n with
  | zero => simp [rest,value_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ,loss,rest_succ]
    ring

/-- One loss is at most the total. -/
theorem loss_le (ht : 0 < t) {y s : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (hsy : ∀ i, t*s i ≤ y i) {k : ℕ}
    (hk : ∀ i, k ≤ i → s i = 0) (j : ℕ) : loss t j (rest y j) (y j) (s j) ≤
      V 0/t-∑ j ∈ range k, s j*rest y (j+1)/((j:ℝ)+1) := by
  have h1 := loss_sum t y s (k+j+1)
  have h2 : ∑ i ∈ range (k+j+1), s i*rest y (i+1)/((i:ℝ)+1) =
      ∑ i ∈ range k, s i*rest y (i+1)/((i:ℝ)+1) := by
    refine (sum_subset (range_mono (by omega)) fun i _ hi => ?_).symm
    rw [hk i (by simpa using hi),zero_mul,zero_div]
  have h3 : 0 ≤ Stationary.rate (k+j+1)*(max (rest y (k+j+1)) 0)^2/t := by
    have := rate_pos (k+j+1); positivity
  have h4 := single_le_sum (f:=fun i => loss t i (rest y i) (y i) (s i))
    (fun i _ => loss_nonneg ht i (hs i) (hsy i)) (mem_range.mpr (show j < k+j+1 by omega))
  rw [h1,h2] at h4
  linarith

/-- No list earns more than C/t. -/
theorem loss_total (ht : 0 < t) {y s : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (hsy : ∀ i, t*s i ≤ y i) (k : ℕ) :
    ∑ j ∈ range k, s j*rest y (j+1)/((j:ℝ)+1) ≤ V 0/t := by
  have h1 := loss_sum t y s k
  have h2 := sum_nonneg fun i (_ : i ∈ range k) => loss_nonneg ht i (z:=rest y i) (hs i) (hsy i)
  have h3 : 0 ≤ Stationary.rate k*(max (rest y k) 0)^2/t := by
    have := rate_pos k; positivity
  linarith

/-- One position with vanishing loss. -/
theorem loss_limit (ht : 0 < t) (n : ℕ) {z y s : ℕ → ℝ} (hs : ∀ i, 0 ≤ s i) (hsy : ∀ i, t*s i ≤ y i)
    (hz : Tendsto z atTop (𝓝 (left n)))
    (hl : Tendsto (fun i => loss t n (z i) (y i) (s i)) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 (x (n+1))) ∧ Tendsto s atTop (𝓝 (x (n+1)/t)) := by
  have hZ := left_pos n
  have hr := rate_pos n
  have hc := curve_pos n
  have hy (i) : 0 ≤ y i := (mul_nonneg ht.le (hs i)).trans (hsy i)
  have hroom : ∀ᶠ i in atTop, y i < z i := by
    have h1 : 0 < Stationary.rate n*(left n)^2/t := by positivity
    have h2 : Tendsto (fun i => Stationary.rate n*(max (z i) 0)^2/t) atTop
        (𝓝 (Stationary.rate n*(max (left n) 0)^2/t)) :=
      (((hz.max tendsto_const_nhds).pow 2).const_mul _).div_const _
    rw [max_eq_left hZ.le] at h2
    filter_upwards [hl.eventually_lt h2 h1] with i hi
    by_contra h
    exact absurd (loss_low (t:=t) n (hs i) (not_lt.mp h)) (not_le.mpr hi)
  set θ := x (n+1)/left n with hθ
  have hsq : Tendsto (fun i => (y i-θ*z i)^2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun i => sq_nonneg _) (g:=fun i =>
      loss t n (z i) (y i) (s i)*(t/curve n)) ?_ (by simpa using hl.mul_const (t/curve n))
    filter_upwards [hroom] with i hi
    rw [loss_split ht n _ (hy i) hi]
    have h2 : 0 ≤ y i/t-s i := by rw [sub_nonneg,le_div_iff₀' ht]; exact hsy i
    have h3 : 0 ≤ z i-y i := by linarith
    have h4 : 0 ≤ (y i/t-s i)*(z i-y i)/((n:ℝ)+1)*(t/curve n) := by positivity
    have h5 : curve n*(y i-θ*z i)^2/t*(t/curve n) = (y i-θ*z i)^2 := by field_simp
    rw [add_mul,h5]
    linarith
  have hdiff : Tendsto (fun i => y i-θ*z i) atTop (𝓝 0) := by
    have h1 := hsq.sqrt
    simp only [sqrt_sq_eq_abs,sqrt_zero] at h1
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h1
  have hylim : Tendsto y atTop (𝓝 (x (n+1))) := by
    have h1 := hdiff.add (hz.const_mul θ)
    have h2 : θ*left n = x (n+1) := div_mul_cancel₀ _ hZ.ne'
    simpa [h2] using h1
  refine ⟨hylim,?_⟩
  have hzy : Tendsto (fun i => z i-y i) atTop (𝓝 (left (n+1))) := by
    rw [left_succ]; exact hz.sub hylim
  have hZ' := left_pos (n+1)
  have hgap : Tendsto (fun i => y i/t-s i) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => loss t n (z i) (y i) (s i)*(((n:ℝ)+1)/(z i-y i))) atTop (𝓝 0) := by
      have := hl.mul ((tendsto_const_nhds (x:=(n:ℝ)+1)).div hzy hZ'.ne')
      simpa using this
    refine squeeze_zero' (.of_forall fun i => ?_) ?_ h1
    · rw [sub_nonneg,le_div_iff₀' ht]; exact hsy i
    filter_upwards [hroom] with i hi
    rw [loss_split ht n _ (hy i) hi]
    have h3 : 0 < z i-y i := by linarith
    have h4 : 0 ≤ curve n*(y i-θ*z i)^2/t*(((n:ℝ)+1)/(z i-y i)) := by positivity
    have h5 : (y i/t-s i)*(z i-y i)/((n:ℝ)+1)*(((n:ℝ)+1)/(z i-y i)) = y i/t-s i := by field_simp
    rw [add_mul,h5]
    linarith
  have h1 := (hylim.div_const t).sub hgap
  simpa using h1

/-- Lists with small losses start like the optimal list. -/
theorem close_lists (ht : 0 < t) (r : ℕ) {η : ℝ} (hη : 0 < η) : ∃ κ > 0, ∀ y s : ℕ → ℝ,
    (∀ i, 0 ≤ s i) → (∀ i, t*s i ≤ y i) → (∀ j, loss t j (rest y j) (y j) (s j) < κ) →
      ∀ i < r, |y i-x (i+1)| < η ∧ |s i-x (i+1)/t| < η := by
  by_contra hcon
  push Not at hcon
  choose y s h1 h2 h3 i hi h4 using fun n : ℕ => hcon (1/((n:ℝ)+1)) (by positivity)
  have hloss (j) : Tendsto (fun n => loss t j (rest (y n) j) (y n j) (s n j)) atTop (𝓝 0) :=
    squeeze_zero (fun n => loss_nonneg ht j (h1 n j) (h2 n j)) (fun n => (h3 n j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hrest (j) : Tendsto (fun n => rest (y n) j) atTop (𝓝 (left j)) := by
    induction j with
    | zero => simp [rest,left_zero]
    | succ j ih =>
      simp only [rest_succ,left_succ]
      exact ih.sub (loss_limit ht j (fun n => h1 n j) (fun n => h2 n j) ih (hloss j)).1
  have hall : ∀ᶠ n in atTop, ∀ j ∈ range r, |y n j-x (j+1)| < η ∧ |s n j-x (j+1)/t| < η := by
    rw [eventually_all_finset]
    intro j _
    obtain ⟨a1,a2⟩ := loss_limit ht j (fun n => h1 n j) (fun n => h2 n j) (hrest j) (hloss j)
    filter_upwards [Metric.tendsto_nhds.mp a1 η hη,Metric.tendsto_nhds.mp a2 η hη] with n b1 b2
    exact ⟨b1,b2⟩
  obtain ⟨n,hn⟩ := hall.exists
  obtain ⟨b1,b2⟩ := hn (i n) (mem_range.mpr (hi n))
  exact absurd b2 (not_lt.mpr (h4 n b1))

#print axioms JointRanks.Templates.close_lists
#print axioms JointRanks.Templates.loss_total
end JointRanks.Templates
