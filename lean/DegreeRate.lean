import DegreeCost
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Order.Basic

/-! The power series of I and the largest degree allowed by a budget x. -/
noncomputable section
namespace JointRanks.Degree
open Real Filter Topology

theorem rate_series {x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => (1/((2*(k:ℝ)+1)*(2*k+2)))*x^(2*k+2)) (rate x) := by
  have h1 := (hasSum_log_sub_log_of_abs_lt_one hx).mul_left (x/2)
  have hx2 : |x^2| < 1 := by
    rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hx (by norm_num)
  have h2 := (hasSum_pow_div_log_of_abs_lt_one hx2).mul_left (1/2)
  have h3 := h1.sub h2
  obtain ⟨hx0,hx1⟩ := abs_lt.mp hx
  have p1 : 0 < 1+x := by linarith
  have p2 : 0 < 1-x := by linarith
  have e : x/2*(log (1+x)-log (1-x)) - 1/2*(-log (1-x^2)) = rate x := by
    rw [show 1-x^2 = (1+x)*(1-x) by ring,log_mul p1.ne' p2.ne']
    unfold rate; ring
  rw [e] at h3
  refine h3.congr_fun ?_
  intro k
  have p3 : (0:ℝ) < 2*k+1 := by positivity
  have p4 : (0:ℝ) < k+1 := by positivity
  field_simp
  ring

theorem rate_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ rate x := by
  have := gibbs h0 h1 le_rfl zero_lt_one
  simpa using this

theorem rate_continuous : Continuous rate := by
  have h1 : Continuous fun x : ℝ => (1+x)*log (1+x) :=
    continuous_mul_log.comp (continuous_const.add continuous_id)
  have h2 : Continuous fun x : ℝ => (1-x)*log (1-x) :=
    continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (h1.add h2).div_const 2

/-- I(x)/x² is nondecreasing. -/
theorem rate_square {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) :
    rate x*y^2 ≤ rate y*x^2 := by
  have key : ∀ z, x ≤ z → z < 1 → rate x*z^2 ≤ rate z*x^2 := by
    intro z hxz hz1
    have hz0 : 0 ≤ z := h0.trans hxz
    have hx1 := hxz.trans_lt hz1
    have s1 := (rate_series (abs_lt.mpr ⟨by linarith,hx1⟩)).mul_right (z^2)
    have s2 := (rate_series (abs_lt.mpr ⟨by linarith,hz1⟩)).mul_right (x^2)
    refine hasSum_le (fun k => ?_) s1 s2
    have h2 : x^(2*k) ≤ z^(2*k) := pow_le_pow_left₀ h0 hxz _
    have h3 : 0 ≤ 1/((2*(k:ℝ)+1)*(2*k+2)) := by positivity
    calc _ = 1/((2*(k:ℝ)+1)*(2*k+2))*(x^2*z^2)*x^(2*k) := by ring
      _ ≤ 1/((2*(k:ℝ)+1)*(2*k+2))*(x^2*z^2)*z^(2*k) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  rcases h1.lt_or_eq with h1 | h1
  · exact key y hxy h1
  · subst h1
    rcases hxy.lt_or_eq with hx | hx
    · have c1 : Tendsto (fun z : ℝ => rate x*z^2) (𝓝[<] 1) (𝓝 (rate x*1^2)) :=
        ((continuous_const.mul (continuous_id.pow 2)).tendsto 1).mono_left nhdsWithin_le_nhds
      have c2 : Tendsto (fun z : ℝ => rate z*x^2) (𝓝[<] 1) (𝓝 (rate 1*x^2)) :=
        ((rate_continuous.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto c1 c2 ?_
      filter_upwards [Ioo_mem_nhdsLT hx] with z hz
      exact key z hz.1.le hz.2
    · rw [hx]

theorem rate_upper {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : rate x ≤ x^2*log 2 := by
  have := rate_square h0 h1 le_rfl
  rw [rate_one] at this
  linarith

theorem rate_lower {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x^2/2 ≤ rate x := by
  have key : ∀ z, 0 ≤ z → z < 1 → z^2/2 ≤ rate z := by
    intro z hz0 hz1
    have s := rate_series (abs_lt.mpr ⟨by linarith,hz1⟩)
    have := le_hasSum s 0 fun k _ => by positivity
    norm_num at this
    linarith
  rcases h1.lt_or_eq with h1 | h1
  · exact key x h0 h1
  · have h2 := rate_square (x:=1/2) (y:=1) (by norm_num) (by norm_num) le_rfl
    have h3 := key (1/2) (by norm_num) (by norm_num)
    rw [h1]
    linarith

/-- I(x)/x is nondecreasing. -/
theorem rate_linear {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (h1 : y ≤ 1) : rate x*y ≤ rate y*x := by
  rcases (h0.trans hxy).eq_or_lt with hy | hy
  · have : x = 0 := le_antisymm (hxy.trans hy.ge) h0
    rw [← hy,this]
  · have h2 := rate_square h0 hxy h1
    have h3 := rate_nonneg hy.le h1
    refine le_of_mul_le_mul_right ?_ hy
    calc rate x*y*y = rate x*y^2 := by ring
      _ ≤ rate y*x^2 := h2
      _ = rate y*x*x := by ring
      _ ≤ rate y*x*y := mul_le_mul_of_nonneg_left hxy (mul_nonneg h3 h0)

/-- The degrees with twice the cost at most x. -/
def allowed (d x : ℝ) : Set ℝ := {v | 0 ≤ v ∧ v ≤ d ∧ 2*cost d v ≤ x}
/-- The number u_x. -/
def reach (d x : ℝ) : ℝ := sSup (allowed d x)

variable {d x : ℝ}

theorem allowed_bounded : BddAbove (allowed d x) := ⟨d,fun _ h => h.2.1⟩

theorem allowed_zero (hd : 0 ≤ d) (hx : 0 ≤ x) : (0:ℝ) ∈ allowed d x :=
  ⟨le_rfl,hd,by rw [cost_zero,mul_zero]; exact hx⟩

theorem reach_nonneg (hd : 0 ≤ d) (hx : 0 ≤ x) : 0 ≤ reach d x :=
  le_csSup allowed_bounded (allowed_zero hd hx)

theorem reach_le (hd : 0 ≤ d) (hx : 0 ≤ x) : reach d x ≤ d :=
  csSup_le ⟨_,allowed_zero hd hx⟩ fun _ h => h.2.1

theorem reach_mem (hd : 0 ≤ d) (hx : 0 ≤ x) : reach d x ∈ allowed d x := by
  have hc : IsClosed (allowed d x) := by
    have h1 : Continuous fun v : ℝ => 2*cost d v :=
      continuous_const.mul (continuous_const.mul (rate_continuous.comp (continuous_id.div_const d)))
    exact isClosed_Ici.inter (isClosed_Iic.inter (isClosed_le h1 continuous_const))
  exact hc.csSup_mem ⟨_,allowed_zero hd hx⟩ allowed_bounded

theorem reach_square (hd : 0 < d) (hx : 0 ≤ x) : reach d x^2 ≤ d*x := by
  obtain ⟨h0,h1,h2⟩ := reach_mem hd.le hx
  have h3 := rate_lower (div_nonneg h0 hd.le) ((div_le_one hd).mpr h1)
  unfold cost at h2
  have h4 : reach d x^2 = d*(2*(d*((reach d x/d)^2/2))) := by field_simp
  rw [h4]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ h2) hd.le
  have := mul_le_mul_of_nonneg_left h3 hd.le
  linarith

theorem reach_low (hd : 0 < d) (hx : 0 ≤ x) : min (d^2) (d*x/2) ≤ reach d x^2 := by
  set w := min d √(d*x/2) with hw
  have hw0 : 0 ≤ w := le_min hd.le (sqrt_nonneg _)
  have hwd : w ≤ d := min_le_left _ _
  have hw2 : w^2 ≤ d*x/2 := by
    refine (pow_le_pow_left₀ hw0 (min_le_right _ _) 2).trans_eq (sq_sqrt (by positivity))
  have hm : w ∈ allowed d x := by
    refine ⟨hw0,hwd,?_⟩
    have h1 := rate_upper (div_nonneg hw0 hd.le) ((div_le_one hd).mpr hwd)
    have h2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
    unfold cost
    have h3 : rate (w/d) ≤ (w/d)^2 := h1.trans (mul_le_of_le_one_right (sq_nonneg _) h2)
    have h4 : 2*(d*(w/d)^2) = 2*w^2/d := by field_simp
    calc 2*(d*rate (w/d)) ≤ 2*(d*(w/d)^2) := by gcongr
      _ = 2*w^2/d := h4
      _ ≤ x := by rw [div_le_iff₀ hd]; linarith
  have h5 : w ≤ reach d x := le_csSup allowed_bounded hm
  refine le_trans ?_ (pow_le_pow_left₀ hw0 h5 2)
  rcases le_total d √(d*x/2) with h | h
  · rw [hw,min_eq_left h]; exact min_le_left _ _
  · rw [hw,min_eq_right h,sq_sqrt (by positivity)]; exact min_le_right _ _

theorem reach_mono {x y : ℝ} (hd : 0 ≤ d) (hx : 0 ≤ x) (h : x ≤ y) : reach d x ≤ reach d y :=
  csSup_le_csSup allowed_bounded ⟨_,allowed_zero hd hx⟩ fun _ hv => ⟨hv.1,hv.2.1,hv.2.2.trans h⟩

theorem reach_full {x : ℝ} (hd : 0 < d) (h : 2*d ≤ x) : reach d x = d := by
  refine le_antisymm (reach_le hd.le (by linarith)) (le_csSup allowed_bounded ⟨hd.le,le_rfl,?_⟩)
  have h2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  rw [cost_self hd.ne']
  nlinarith

#print axioms JointRanks.Degree.rate_series
#print axioms JointRanks.Degree.rate_square
#print axioms JointRanks.Degree.reach_square
#print axioms JointRanks.Degree.reach_low
end JointRanks.Degree
