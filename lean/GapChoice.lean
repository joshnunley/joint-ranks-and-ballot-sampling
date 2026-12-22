import GapPlan
import RankingLimit

/-! Choice of the constants. If the design answers strongly enough at rank 0,
every rule with at most τ√m draws has a distortion strictly above 2√(Cm). -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real Filter Topology JointRanks.Reading JointRanks.Stationary

theorem path_scale {r : ℕ} {Ω : Type} (own : Fin r → Ω → Bool) (X : Bool → Fin r → ℝ)
    (Y : Fin r → ℝ) (c : ℝ) (b : Bool) (i : ℕ) (ω : Ω) :
    path (fun b i => X b i/c) (fun i => Y i/c) own b i ω = path X Y own b i ω/c := by
  unfold path
  rw [sum_div]
  refine sum_congr rfl fun j _ => ?_
  split
  · split <;> ring
  · simp

theorem left_le_one (n : ℕ) : left n ≤ 1 := by
  induction n with
  | zero => exact left_zero.le
  | succ n ih => rw [left_succ]; linarith [x_pos (n+1)]

theorem gap_tendsto : Tendsto gap atTop (𝓝 0) := by
  have h (n : ℕ) : gap n ≤ 1/((n:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity),mul_comm,← left_gap]
    exact left_le_one _
  exact squeeze_zero (fun n => (gap_pos n).le) h tendsto_one_div_add_atTop_nhds_zero_nat

theorem tail_tendsto : Tendsto (fun r => left r * gap r/2) atTop (𝓝 0) := by
  refine squeeze_zero (fun r => ?_) (fun r => ?_) gap_tendsto
  · have := left_pos r; have := gap_pos r; positivity
  · have h1 := left_le_one r; have h2 := gap_pos r; have h3 := left_pos r
    nlinarith

namespace Design
variable {J : ℕ} (δ : Design J)

theorem net_deep {i : ℕ} (hi : J ≤ i) : δ.net i = 0 := by
  unfold net dev
  refine sum_eq_zero fun ω _ => ?_
  split
  · rfl
  · rename_i ho
    rw [sum_eq_zero,mul_zero]
    intro j hj
    have hj' := mem_range.mp hj
    split
    · have : j = i := by omega
      rw [this,if_neg ho]
    · rfl

/-- What the constants μ and κ must satisfy. -/
structure Fits (κ μ τ K : ℝ) : Prop where
  κ_pos : 0 < κ
  μ_pos : 0 < μ
  μ_le : μ ≤ 1
  τ_pos : 0 < τ
  K_pos : 0 < K
  small : τ*κ ≤ 1
  room : κ * δ.total ≤ 1
  own_ok : ∀ i ≤ J, μ*τ*δ.net i ≤ gap i
  line_ok : ∀ j ≤ J, δ.line κ μ τ (j+1) ≤ δ.line κ μ τ j
  turn_ok : ∀ b, ∀ j ≤ J, 0 ≤ δ.line κ μ τ j - δ.line κ μ τ (j+1) + δ.turn κ μ τ b j
  ν_ok : ∀ i ≤ J, κ < gap i
  off_ok : ∀ i ≤ J, δ.line κ μ τ i * ((1 + if i = 0 then 0 else κ^2/2) -
    κ * if δ.used i then 1/gap i else 0) - κ^2*(μ*τ/2*δ.net i) ≤ δ.ν κ i * (1+κ^2/2+K*κ^3)
  worth_pos : 0 < V 0 + κ^2 * δ.excess κ μ τ
  worth_lt : V 0 + κ^2 * δ.excess κ μ τ < 1
  gain_pos : 0 < gap 0 * (1+κ^2/2) - κ^3*(1/2+μ*τ*δ.net 0/(2*gap 0))
  gain_big : 4*V 0*(V 0 + κ^2 * δ.excess κ μ τ)*(1+κ^2/2+K*κ^3)^2 <
    (gap 0 * (1+κ^2/2) - κ^3*(1/2+μ*τ*δ.net 0/(2*gap 0)))^2

variable {κ μ τ K : ℝ} {δ}

theorem Fits.bound (h : δ.Fits κ μ τ K) : ∃ B, 2*√(V 0) < B ∧
    ∀ᶠ m : ℕ in atTop, ∀ T (limit : Asked T m → Prop), limit (fun _ => ∅) → (T:ℝ) ≤ τ*√m →
      B*√m ≤ distortion T m limit := by
  have hκ := h.κ_pos
  have hV := value_pos
  set u := 1+κ^2/2+K*κ^3 with hu
  set Γ := gap 0 * (1+κ^2/2) - κ^3*(1/2+μ*τ*δ.net 0/(2*gap 0)) with hΓ
  set v := V 0 + κ^2 * δ.excess κ μ τ with hv
  have hK3 : 0 < K*κ^3 := mul_pos h.K_pos (by positivity)
  have hZu : 1+κ^2/2 ≤ u := by linarith
  have hu1 : 1 ≤ u := by nlinarith [sq_nonneg κ]
  have hu0 : 0 < u := by linarith
  have hκu : 0 < κ*u := mul_pos hκ hu0
  have hv0 := h.worth_pos
  -- a bound above the constant, then a long enough list
  have h1 : 2*√(V 0) * √v < Γ/u := by
    rw [lt_div_iff₀ hu0]
    refine lt_of_pow_lt_pow_left₀ 2 h.gain_pos.le ?_
    refine lt_of_eq_of_lt ?_ h.gain_big
    calc _ = 4*(√(V 0))^2*(√v)^2*u^2 := by ring
      _ = _ := by rw [sq_sqrt hV.le,sq_sqrt hv0.le]
  have hsv := sqrt_pos.mpr hv0
  obtain ⟨B,hB1,hB2⟩ := exists_between ((lt_div_iff₀ hsv).mpr h1)
  have hB0 : 0 < B := lt_of_le_of_lt (by positivity) hB1
  rw [lt_div_iff₀ hsv] at hB2
  have ht : Tendsto (fun r => V 0 + left r * gap r/2 + κ^2 * δ.excess κ μ τ) atTop (𝓝 v) := by
    have := (tail_tendsto.const_add (V 0)).add_const (κ^2 * δ.excess κ μ τ)
    rwa [add_zero] at this
  have e1 := ht.eventually_lt_const h.worth_lt
  have e2 := ht.eventually_const_lt hv0
  have e3 := ((ht.sqrt).const_mul B).eventually_lt_const hB2
  obtain ⟨r,e1,e2,e3,hr⟩ := (e1.and (e2.and (e3.and (eventually_gt_atTop (J+1))))).exists
  refine ⟨B,hB1,?_⟩
  have hJr : J < r := by omega
  set w := V 0 + left r * gap r/2 + κ^2 * δ.excess κ μ τ with hw
  have hline (i : ℕ) (hi : J < i) : δ.line κ μ τ i = gap i := by
    unfold line
    rw [δ.net_deep hi.le,if_neg (by omega)]; ring
  have hYn (j : ℕ) (hj : j < r) : 0 ≤ δ.lineTo r κ μ τ j - δ.lineTo r κ μ τ (j+1) := by
    unfold lineTo
    rw [if_pos hj]
    rcases Nat.lt_or_ge J j with hJ | hJ
    · rw [hline j hJ,hline (j+1) (by omega)]
      split
      · linarith [gap_anti j]
      · linarith [gap_pos j]
    · rw [if_pos (by omega)]
      linarith [h.line_ok j hJ]
  have hY (i : Fin r) : 0 ≤ δ.Yr r κ μ τ i := mul_nonneg (by positivity) (hYn _ i.isLt)
  have hX (b) (i : Fin r) : 0 ≤ δ.Xr r κ μ τ b i := by
    unfold Xr X
    split
    · rename_i hiu
      have hiJ := δ.used_le _ hiu
      have h2 := h.turn_ok b _ hiJ
      unfold Y lineTo
      rw [if_pos i.isLt,if_pos (by omega : i.val+1 < r),← mul_add]
      exact mul_nonneg (by positivity) h2
    · exact le_rfl
  have hν (i : ℕ) : 0 < δ.ν κ i := by
    unfold ν
    split
    · rename_i hiu; linarith [h.ν_ok i (δ.used_le _ hiu)]
    · linarith [gap_pos i]
  have hload : load (fun b i => δ.Xr r κ μ τ b i/(κ*u)) (fun i => δ.Yr r κ μ τ i/(κ*u))
      (fun i => δ.ν κ i.val/κ) = w/(κ^2*u) := by
    rw [hw,← δ.load_eq κ μ τ hκ.le hJr]
    unfold load
    simp only [← sum_div]
    have a1 : mix (fun b => (∑ i, δ.Xr r κ μ τ b i)/(κ*u)) =
        mix (fun b => ∑ i, δ.Xr r κ μ τ b i)/(κ*u) := by unfold mix; ring
    have a2 : ∑ i : Fin r, δ.ν κ i.val/κ * (δ.Yr r κ μ τ i/(κ*u)) =
        (∑ i : Fin r, δ.ν κ i.val * δ.Yr r κ μ τ i)/(κ*(κ*u)) := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring_nf
    rw [a1,a2]
    field_simp
  have hmixP : mix (mass (δ.p κ)) = 1+κ^2/2 := by
    unfold mix; rw [δ.mass_false,δ.mass_true]; ring
  have hroot : √(mix (mass (δ.p κ)) * load (fun b i => δ.Xr r κ μ τ b i/(κ*u))
      (fun i => δ.Yr r κ μ τ i/(κ*u)) (fun i => δ.ν κ i.val/κ)) ≤ √w/κ := by
    rw [hmixP,hload]
    have : √w/κ = √(w/κ^2) := by rw [sqrt_div e2.le,sqrt_sq hκ.le]
    rw [this]
    refine sqrt_le_sqrt ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hZu (by positivity : 0 ≤ w*κ^2)
    linarith
  have hw1 : √w < 1 := by rw [sqrt_lt' one_pos]; simpa using e1
  refine gap_real (own:=δ.ownr r) (p:=δ.p κ) (X:=fun b i => δ.Xr r κ μ τ b i/(κ*u))
    (Y:=fun i => δ.Yr r κ μ τ i/(κ*u)) (ν:=fun i => δ.ν κ i.val/κ) (J:=⟨J,hJr⟩) (μ:=μ) (θ:=τ*κ)
    ?_ ?_ (δ.mass_false κ).ge (fun b i => div_nonneg (hX b i) hκu.le)
    (fun i => div_nonneg (hY i) hκu.le) (fun i => div_pos (hν _) hκ) h.μ_pos.le h.τ_pos.le hB0.le
    ?_ ?_ ?_ ?_ ?_
  · rintro b (ω | c)
    · exact mul_nonneg hκ.le (δ.q_nonneg ω)
    · cases c
      · change 0 ≤ 1 - κ*δ.total; linarith [h.room]
      · change 0 ≤ if b then κ^2 else 0; split <;> positivity
  · rintro (ω | c)
    · exact .inl rfl
    · cases c
      · exact .inl rfl
      · exact .inr rfl
  · intro b i
    simp only [path_scale]
    have a1 := δ.own_column κ μ τ hκ.le hJr i.isLt b
    have a2 : (∑ ω, if δ.ownr r i ω then δ.p κ b ω *
        (path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i.val ω/(κ*u)) else 0) =
        (∑ ω, if δ.owns i.val ω then δ.p κ b ω *
          path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i.val ω else 0)/(κ*u) := by
      rw [sum_div]
      refine sum_congr rfl fun ω _ => ?_
      split <;> ring
    refine (a2.trans (congrArg (·/(κ*u)) a1)).le.trans ?_
    have htilt : -1 ≤ tilt μ (τ*κ) b := by
      have := h.small; have := h.μ_le; have := h.μ_pos
      unfold tilt
      split
      · linarith
      · nlinarith
    have hiJ : (i = (⟨J,hJr⟩ : Fin r)) ↔ i.val = J := Fin.ext_iff
    rw [div_le_iff₀ hκu]
    by_cases hi : δ.used i.val = true
    · rw [if_pos hi]
      by_cases hJ : i.val = J
      · rw [if_pos (hiJ.mpr hJ),if_pos hJ,hJ,δ.net_deep le_rfl]
        have : (1 + tilt μ (τ*κ) b)*1 ≤ (1 + tilt μ (τ*κ) b)*u :=
          mul_le_mul_of_nonneg_left hu1 (by linarith)
        have := mul_le_mul_of_nonneg_left this hκ.le
        simp only [mul_zero,zero_div,ite_self,add_zero]
        linarith
      · rw [if_neg (fun e => hJ (hiJ.mp e)),if_neg hJ]
        have hg := gap_pos i.val
        have a3 : (if i.val = 0 then 0 else κ^2*(μ*τ/2*δ.net i.val)/gap i.val) ≤ κ^2/2 := by
          split
          · positivity
          · rw [div_le_iff₀ hg]
            have := mul_le_mul_of_nonneg_left (h.own_ok _ (δ.used_le _ hi))
              (by positivity : 0 ≤ κ^2/2)
            linarith
        have := mul_le_mul_of_nonneg_left (a3.trans (by linarith : κ^2/2 ≤ u-1)) hκ.le
        linarith
    · rw [if_neg hi]
      have hJ : ¬ i = (⟨J,hJr⟩ : Fin r) := fun e => hi (by rw [hiJ.mp e]; exact δ.used_last)
      rw [if_neg hJ]
      linarith
  · intro i
    simp only [path_scale]
    have a1 := δ.off_column κ μ τ hJr i.isLt
    have a2 (b) : (∑ ω, if δ.ownr r i ω then 0 else δ.p κ b ω *
        (path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i.val ω/(κ*u))) =
        (∑ ω, if δ.owns i.val ω then 0 else δ.p κ b ω *
          path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i.val ω) * (1/(κ*u)) := by
      rw [sum_mul]
      refine sum_congr rfl fun ω _ => ?_
      split <;> ring
    simp only [a2]
    rw [mix_mul,a1,mul_one_div,div_le_div_iff₀ hκu hκ]
    have a3 : δ.line κ μ τ i.val * ((1 + if i.val = 0 then 0 else κ^2/2) -
        κ * if δ.used i.val then 1/gap i.val else 0) - κ^2*(μ*τ/2*δ.net i.val) ≤ δ.ν κ i.val * u := by
      rcases Nat.lt_or_ge J i.val with hJ | hJ
      · have hi : ¬ δ.used i.val = true := fun e => by have := δ.used_le _ e; omega
        unfold ν
        rw [hline _ hJ,δ.net_deep hJ.le,if_neg hi,if_neg hi,if_neg (by omega)]
        have := mul_le_mul_of_nonneg_left hZu (gap_pos i.val).le
        linarith
      · exact h.off_ok _ hJ
    have := mul_le_mul_of_nonneg_right a3 hκ.le
    linarith
  · rw [hload]; positivity
  · rw [δ.mass_false,δ.mass_true,add_sub_cancel_left]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hroot (mul_nonneg h.τ_pos.le (sq_nonneg κ))) ?_
    calc τ*κ^2*(√w/κ) = τ*κ*√w := by field_simp
      _ < τ*κ*1 := mul_lt_mul_of_pos_left hw1 (mul_pos h.τ_pos hκ)
      _ = _ := mul_one _
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hroot hB0.le) ?_
    simp only [path_scale]
    have a2 (b) : (∑ ω, δ.p κ b ω *
        (path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b 0 ω/(κ*u))) =
        (∑ ω, δ.p κ b ω * path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b 0 ω) * (1/(κ*u)) := by
      rw [sum_mul]
      exact sum_congr rfl fun ω _ => by ring
    simp only [a2]
    rw [mix_mul,δ.gain_eq κ μ τ hκ.le hJr,mul_one_div]
    have := div_lt_div_of_pos_right e3 hκ
    calc _ = B*√w/κ := by ring
      _ < Γ/u/κ := this
      _ = _ := by rw [div_div,mul_comm u κ]

theorem off_gap (i : ℕ) : δ.ν κ i * (1+κ^2/2+K*κ^3) - (δ.line κ μ τ i *
    ((1 + if i = 0 then 0 else κ^2/2) - κ * if δ.used i then 1/gap i else 0) -
      κ^2*(μ*τ/2*δ.net i)) = κ^3 * (if i = 0 then (gap 0-κ)*K + μ*τ/2*δ.net 0/gap 0 else
        if δ.used i then (gap i-κ)*K - 1/2 - κ*(μ*τ/2*δ.net i)/2 + μ*τ/2*δ.net i/gap i
        else gap i*K - κ*(μ*τ/2*δ.net i)/2) := by
  have hg := gap_pos i
  have hg0 := gap_pos 0
  unfold ν line
  by_cases h0 : i = 0
  · subst h0
    simp only [if_true,δ.used_zero]
    field_simp; ring
  · by_cases hu : δ.used i = true
    · simp only [h0,hu,if_true,if_false]
      field_simp; ring
    · simp only [h0,hu,if_false,Bool.false_eq_true]
      field_simp; ring

variable (δ) in
theorem gain_gap (κ μ τ K : ℝ) :
    (gap 0 * (1+κ^2/2) - κ^3*(1/2+μ*τ*δ.net 0/(2*gap 0)))^2 -
      4*V 0*(V 0 + κ^2 * δ.excess κ μ τ)*(1+κ^2/2+K*κ^3)^2 =
    κ^2 * (-2*gap 0*(1+κ^2/2+K*κ^3)*κ*(gap 0*K+(1/2+μ*τ*δ.net 0/(2*gap 0))) +
      κ^4*(gap 0*K+(1/2+μ*τ*δ.net 0/(2*gap 0)))^2 -
        2*gap 0*δ.excess κ μ τ*(1+κ^2/2+K*κ^3)^2) := by
  have h : V 0 = gap 0/2 := by linarith [gap_zero]
  rw [h]
  generalize 1/2+μ*τ*δ.net 0/(2*gap 0) = c
  generalize δ.excess κ μ τ = E
  ring

theorem fits_exists (hτ : 0 < τ) (hP : τ * x (J+1) < gap 0 * δ.pull) :
    ∃ κ μ K, δ.Fits κ μ τ K := by
  have hg0 := gap_pos 0
  have pos0 : ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < μ := self_mem_nhdsWithin
  have near {f : ℝ → ℝ} (hf : ContinuousAt f 0) (h : 0 < f 0) : ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < f μ :=
    nhdsWithin_le_nhds (hf.eventually_const_lt h)
  -- the constant μ
  have m1 := near (f:=fun μ => 1-μ) (by fun_prop) (by norm_num)
  have m2 : ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ i ∈ range (J+1), 0 < gap i - μ*τ*δ.net i :=
    (eventually_all_finset _).mpr fun i _ => near (by fun_prop) (by simpa using gap_pos i)
  have m3 : ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ j ∈ range (J+1), 0 < gap j - gap (j+1) - μ*|δ.ψ j| :=
    (eventually_all_finset _).mpr fun j _ => near (by fun_prop) (by simpa using gap_anti j)
  have m4 := near (f:=fun μ => gap 0 - gap 1 - μ*|δ.pull|) (by fun_prop) (by simpa using gap_anti 0)
  obtain ⟨μ,hμ,m1,m2,m3,m4⟩ := (pos0.and (m1.and (m2.and (m3.and m4)))).exists
  let a (i : ℕ) : ℝ := μ*τ/2*δ.net i
  let K : ℝ := ∑ i ∈ range (J+1), (1/2+|a i|/gap i)/gap i + 1
  have hKt (i : ℕ) : 0 ≤ (1/2+|a i|/gap i)/gap i := by have := gap_pos i; positivity
  have hK0 : 0 < K := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => hKt i) one_pos
  have hK (i : ℕ) (hi : i ∈ range (J+1)) : 1/2+|a i|/gap i < gap i*K := by
    have h1 := single_le_sum (f:=fun i => (1/2+|a i|/gap i)/gap i) (fun i _ => hKt i) hi
    have h2 : (1/2+|a i|/gap i)/gap i < K := lt_of_le_of_lt h1 (lt_add_one _)
    rw [div_lt_iff₀ (gap_pos i)] at h2
    linarith
  have ha (i : ℕ) : -(|a i|/gap i) ≤ a i/gap i := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le _) (gap_pos i).le
  -- the mass κ
  have hE : ContinuousAt (fun κ => δ.excess κ μ τ) 0 := by
    unfold excess
    refine ContinuousAt.sub (ContinuousAt.add (ContinuousAt.div_const (ContinuousAt.sub
      continuousAt_const (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp))) _) (by fun_prop))
      (by fun_prop)
  have hE0 : δ.excess 0 μ τ < 0 := by
    have h : δ.excess 0 μ τ = -(μ/2*(gap 0*δ.pull-τ*x (J+1))) := by unfold excess; simp; ring
    rw [h]
    have := mul_pos (half_pos hμ) (sub_pos.mpr hP)
    linarith
  have hline (i : ℕ) : ContinuousAt (fun κ => δ.line κ μ τ i) 0 := by unfold line; fun_prop
  have hline0 (i : ℕ) : δ.line 0 μ τ i = gap i := by simp [line]
  have hV := gap_zero
  have hx1 := x_one
  have hx1' := x_pos 1
  have k1 := near (f:=fun κ => 1-τ*κ) (by fun_prop) (by simp)
  have k2 := near (f:=fun κ => 1-κ*δ.total) (by fun_prop) (by simp)
  have k3 : ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ j ∈ range (J+1), 0 < δ.line κ μ τ j - δ.line κ μ τ (j+1) :=
    (eventually_all_finset _).mpr fun j _ => near ((hline _).sub (hline _))
      (by simpa only [hline0,sub_pos] using gap_anti j)
  have k4 : ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ b, ∀ j ∈ range (J+1),
      0 < δ.line κ μ τ j - δ.line κ μ τ (j+1) + δ.turn κ μ τ b j := by
    refine eventually_all.mpr fun b => (eventually_all_finset _).mpr fun j hj => ?_
    have hc : ContinuousAt (fun κ => δ.turn κ μ τ b j) 0 := by
      unfold turn first tilt
      cases b
      · simp only [Bool.false_eq_true,if_false]
        by_cases h0 : j = 0
        · simp only [h0,if_true]
          exact ContinuousAt.add (by fun_prop) (ContinuousAt.sub (by fun_prop) (hline 0))
        · simp only [h0,if_false]; fun_prop
      · simp only [if_true]
        by_cases h0 : j = 0
        · simp only [h0,if_true]
          exact ContinuousAt.add (by fun_prop) (ContinuousAt.sub
            (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)) (hline 0))
        · simp only [h0,if_false]; fun_prop
    refine near (((hline _).sub (hline _)).add hc) ?_
    have h3 := m3 j hj
    have h4 := le_abs_self (δ.ψ j)
    have h5 := neg_abs_le (δ.ψ j)
    have h6 := le_abs_self δ.pull
    have h7 := neg_abs_le δ.pull
    have h8 := mul_le_mul_of_nonneg_left h4 hμ.le
    have h9 := mul_le_mul_of_nonneg_left h5 hμ.le
    have h10 := mul_le_mul_of_nonneg_left h6 hμ.le
    have h11 := mul_le_mul_of_nonneg_left h7 hμ.le
    simp only [hline0]
    unfold turn first tilt
    rw [hline0]
    by_cases h0 : j = 0
    · subst h0
      cases b <;> simp [δ.ψ_zero] <;> linarith
    · cases b <;> simp [h0] <;> linarith
  have k5 : ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ i ∈ range (J+1), 0 < gap i - κ :=
    (eventually_all_finset _).mpr fun i _ => near (by fun_prop) (by simpa using gap_pos i)
  have k6 : ∀ᶠ κ in 𝓝[>] (0:ℝ), ∀ i ∈ range (J+1), 0 < (if i = 0 then (gap 0-κ)*K + a 0/gap 0 else
        if δ.used i then (gap i-κ)*K - 1/2 - κ*a i/2 + a i/gap i else gap i*K - κ*a i/2) := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    have h1 := hK i hi
    have h2 := ha i
    have h3 : 0 ≤ |a i|/gap i := div_nonneg (abs_nonneg _) (gap_pos i).le
    by_cases h0 : i = 0
    · subst h0
      simp only [if_true]
      exact near (by fun_prop) (by simp only [sub_zero]; linarith)
    · simp only [h0,if_false]
      split
      · exact near (by fun_prop) (by simp only [sub_zero,zero_mul,zero_div]; linarith)
      · exact near (by fun_prop) (by simp only [sub_zero,zero_mul,zero_div]; linarith)
  have k7 := near (f:=fun κ => V 0 + κ^2 * δ.excess κ μ τ)
    (continuousAt_const.add (ContinuousAt.mul (by fun_prop) hE)) (by simp; linarith)
  have k8 := near (f:=fun κ => 1 - (V 0 + κ^2 * δ.excess κ μ τ))
    (continuousAt_const.sub (continuousAt_const.add (ContinuousAt.mul (by fun_prop) hE)))
    (by simp; linarith)
  have k9 := near (f:=fun κ => gap 0 * (1+κ^2/2) - κ^3*(1/2+μ*τ*δ.net 0/(2*gap 0)))
    (by fun_prop) (by simpa using hg0)
  have k10 := near (f:=fun κ =>
      -2*gap 0*(1+κ^2/2+K*κ^3)*κ*(gap 0*K+(1/2+μ*τ*δ.net 0/(2*gap 0))) +
      κ^4*(gap 0*K+(1/2+μ*τ*δ.net 0/(2*gap 0)))^2 -
        2*gap 0*δ.excess κ μ τ*(1+κ^2/2+K*κ^3)^2)
    (ContinuousAt.sub (by fun_prop) ((continuousAt_const.mul hE).mul (by fun_prop)))
    (by
      have := mul_pos hg0 (neg_pos.mpr hE0)
      norm_num
      linarith)
  obtain ⟨κ,hκ,k1,k2,k3,k4,k5,k6,k7,k8,k9,k10⟩ := (pos0.and (k1.and (k2.and (k3.and (k4.and
    (k5.and (k6.and (k7.and (k8.and (k9.and k10)))))))))).exists
  have hmem {i : ℕ} (hi : i ≤ J) : i ∈ range (J+1) := mem_range.mpr (by omega)
  refine ⟨κ,μ,K,{
    κ_pos := hκ
    μ_pos := hμ
    μ_le := by linarith
    τ_pos := hτ
    K_pos := hK0
    small := by linarith
    room := by linarith
    own_ok := fun i hi => by linarith [m2 i (hmem hi)]
    line_ok := fun j hj => by linarith [k3 j (hmem hj)]
    turn_ok := fun b j hj => (k4 b j (hmem hj)).le
    ν_ok := fun i hi => by linarith [k5 i (hmem hi)]
    off_ok := fun i hi => ?_
    worth_pos := k7
    worth_lt := by linarith
    gain_pos := k9
    gain_big := ?_ }⟩
  · have h1 := δ.off_gap (κ:=κ) (μ:=μ) (τ:=τ) (K:=K) i
    have h2 := mul_pos (by positivity : 0 < κ^3) (k6 i (hmem hi))
    linarith
  · have h1 := δ.gain_gap κ μ τ K
    have h2 := mul_pos (by positivity : 0 < κ^2) k10
    linarith

variable (δ) in
/-- A design with a strong enough answer forces a strict gap. -/
theorem forces (hτ : 0 < τ) (hP : τ * x (J+1) < gap 0 * δ.pull) : ∃ B, 2*√(V 0) < B ∧
    ∀ᶠ m : ℕ in atTop, ∀ T (limit : Asked T m → Prop), limit (fun _ => ∅) → (T:ℝ) ≤ τ*√m →
      B*√m ≤ distortion T m limit := by
  obtain ⟨κ,μ,K,h⟩ := fits_exists hτ hP
  exact h.bound

#print axioms JointRanks.Rankings.Design.Fits.bound
#print axioms JointRanks.Rankings.Design.forces
end Design
end JointRanks.Rankings
