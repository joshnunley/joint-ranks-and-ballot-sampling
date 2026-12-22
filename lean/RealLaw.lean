import RationalLaw
import Mathlib.Topology.Algebra.Order.Floor

/-! Voters with laws of real weights. Large electorates approximate such laws, so
a rule that has a guarantee on every electorate also satisfies its averaged form
for real weights. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology
variable {T m : ℕ} {Ω Θ : Type} [Fintype Ω] [Fintype Θ] {limit : Asked T m → Prop}

/-- Rational laws that converge to a real law. -/
def rounded [DecidableEq Ω] (w : Ω → ℝ) (o : Ω) (N : ℕ) (ω : Ω) : ℝ :=
  if ω = o then 1 - ∑ ν ∈ univ.erase o, (⌊w ν * N⌋₊ : ℝ)/N else (⌊w ω * N⌋₊ : ℝ)/N

variable [DecidableEq Ω]

theorem rounded_total (w : Ω → ℝ) (o : Ω) (N : ℕ) : ∑ ω, rounded w o N ω = 1 := by
  rw [← add_sum_erase _ _ (mem_univ o)]
  unfold rounded
  rw [if_pos rfl,sum_congr rfl fun ω hω => if_neg (mem_erase.mp hω).1]
  ring

theorem floor_share {t : ℝ} (ht : 0 ≤ t) (N : ℕ) : (⌊t * N⌋₊ : ℝ)/N ≤ t := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simpa using ht
  · rw [div_le_iff₀ (Nat.cast_pos.mpr h)]
    exact Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg _))

theorem rounded_nonneg {w : Ω → ℝ} (h0 : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (o : Ω) (N : ℕ)
    (ω : Ω) : 0 ≤ rounded w o N ω := by
  unfold rounded
  split
  · have h2 : ∑ ν ∈ univ.erase o, (⌊w ν * N⌋₊ : ℝ)/N ≤ ∑ ν ∈ univ.erase o, w ν :=
      sum_le_sum fun ν _ => floor_share (h0 ν) N
    have h3 := add_sum_erase univ w (mem_univ o)
    have := h0 o
    linarith
  · positivity

theorem rounded_rational (w : Ω → ℝ) (o : Ω) (N : ℕ) (ω : Ω) :
    ∃ r : ℚ, (r:ℝ) = rounded w o N ω := by
  refine ⟨if ω = o then 1 - ∑ ν ∈ univ.erase o, (⌊w ν * N⌋₊ : ℚ)/N else (⌊w ω * N⌋₊ : ℚ)/N,?_⟩
  unfold rounded
  split <;> push_cast <;> rfl

theorem floor_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun N : ℕ => (⌊t * N⌋₊ : ℝ)/N) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop

theorem rounded_limit {w : Ω → ℝ} (h0 : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (o ω : Ω) :
    Tendsto (fun N : ℕ => rounded w o N ω) atTop (𝓝 (w ω)) := by
  unfold rounded
  by_cases h : ω = o
  · simp only [h,if_true]
    have h2 : Tendsto (fun N : ℕ => 1 - ∑ ν ∈ univ.erase o, (⌊w ν * N⌋₊ : ℝ)/N) atTop
        (𝓝 (1 - ∑ ν ∈ univ.erase o, w ν)) :=
      tendsto_const_nhds.sub (tendsto_finsetSum _ fun ν _ => floor_limit (h0 ν))
    have h3 := add_sum_erase univ w (mem_univ o)
    rwa [show 1 - ∑ ν ∈ univ.erase o, w ν = w o by linarith] at h2
  · simp only [h,if_false]
    exact floor_limit (h0 ω)

/-- Chance that c is elected when the draws follow w and voters of type ω report B ω. -/
def emitted (w : Ω → ℝ) (ρ : Rule T m limit) (B : Ω → Ballot m) (c : Fin m) : ℝ :=
  sampled w fun x => ρ.output (fun j => B (x j)) c

omit [DecidableEq Ω] in
theorem emitted_nonneg {w : Ω → ℝ} (h0 : ∀ ω, 0 ≤ w ω) (ρ : Rule T m limit) (B : Ω → Ballot m)
    (c : Fin m) : 0 ≤ emitted w ρ B c := sampled_nonneg h0 fun _ => (ρ.output_lottery _).1 _

omit [DecidableEq Ω] in
/-- The chances of election change little with the law, uniformly over all rules. -/
theorem emitted_near (w w' : Ω → ℝ) (ρ : Rule T m limit) (B : Ω → Ballot m) (c : Fin m) :
    emitted w' ρ B c ≤ emitted w ρ B c + ∑ x : Fin T → Ω, |∏ j, w' (x j) - ∏ j, w (x j)| := by
  unfold emitted sampled
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h1 := (ρ.output_lottery fun j => B (x j)).1 c
  have h2 : ρ.output (fun j => B (x j)) c ≤ 1 := by
    rw [← (ρ.output_lottery fun j => B (x j)).2]
    exact single_le_sum (fun c _ => (ρ.output_lottery fun j => B (x j)).1 c) (mem_univ c)
  have h3 := le_abs_self (∏ j, w' (x j) - ∏ j, w (x j))
  have h4 := abs_nonneg (∏ j, w' (x j) - ∏ j, w (x j))
  nlinarith

omit [Fintype Θ] in
/-- One guarantee on an electorate that realizes rational laws. -/
theorem realized_guarantee {n : ℕ} {φ : Fin n → Ω} {w : Ω → ℝ} (hφ : Realizes φ w)
    {ρ : Rule T m limit} {F : ℝ} (hρ : guarantees n ρ F) {B : Ω → Ballot m}
    {u : Ω → Fin m → ℝ} (hu : ∀ ω, agrees (B ω) (u ω)) (a : Fin m) :
    ∑ ω, w ω * u ω a ≤ F * ∑ c, emitted w ρ B c * ∑ ω, w ω * u ω c := by
  have hwel (c) : welfare (fun i => u (φ i)) c = ∑ ω, w ω * u ω c := by
    rw [← hφ.mean fun ω => u ω c,← mul_sum]
    unfold welfare
    ring
  have h := hρ (fun i => B (φ i)) (fun i => u (φ i)) (fun i => hu (φ i)) a
  rw [hwel] at h
  refine h.trans_eq ?_
  congr 1
  unfold earned
  refine (hφ.sampled (T:=T) fun y =>
    ∑ c, ρ.output (fun j => B (y j)) c * welfare (fun i => u (φ i)) c).trans ?_
  rw [sampled_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [hwel,mul_comm,emitted,← sampled_mul]
  exact congrArg _ (funext fun y => mul_comm _ _)

/-- Averaged guarantees for laws with real weights. If every rule gives at most U on the
right, the factor times U is at least the weighted welfare of the rivals. -/
theorem real_guarantee {w : Θ → Ω → ℝ} (h0 : ∀ θ ω, 0 ≤ w θ ω) (h1 : ∀ θ, ∑ ω, w θ ω = 1)
    {F : ℝ} (hF : F ∈ factors T m limit) {B : Ω → Ballot m} {u : Θ → Ω → Fin m → ℝ}
    (hu : ∀ θ ω, agrees (B ω) (u θ ω)) (a : Θ → Fin m) {z : Θ → ℝ} (hz : ∀ θ, 0 ≤ z θ) {U : ℝ}
    (hU : ∀ ρ : Rule T m limit,
      ∑ θ, z θ * ∑ c, emitted (w θ) ρ B c * ∑ ω, w θ ω * u θ ω c ≤ U) :
    ∑ θ, z θ * ∑ ω, w θ ω * u θ ω (a θ) ≤ F * U := by
  rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
  · simp only [univ_eq_empty,sum_empty] at hU ⊢
    exact mul_nonneg hF.1 (hU (hF.2 1 one_pos).choose)
  have hΩ : Nonempty Ω := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := h1 θ₀
    simp at this
  obtain ⟨o⟩ := hΩ
  let v (N : ℕ) (θ : Θ) : Ω → ℝ := rounded (w θ) o N
  have hv (θ ω) : Tendsto (fun N => v N θ ω) atTop (𝓝 (w θ ω)) := rounded_limit (h0 θ) (h1 θ) o ω
  have hv0 (N θ ω) : 0 ≤ v N θ ω := rounded_nonneg (h0 θ) (h1 θ) o N ω
  let e (N : ℕ) (θ : Θ) : ℝ := ∑ x : Fin T → Ω, |∏ j, v N θ (x j) - ∏ j, w θ (x j)|
  have he (θ) : Tendsto (fun N => e N θ) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N => e N θ) atTop
        (𝓝 (∑ x : Fin T → Ω, |∏ j, w θ (x j) - ∏ j, w θ (x j)|)) :=
      tendsto_finsetSum _ fun x _ => ((tendsto_finsetProd _ fun j _ => hv θ (x j)).sub_const _).abs
    simpa using h2
  let g (N : ℕ) (θ : Θ) (c : Fin m) : ℝ := ∑ ω, v N θ ω * u θ ω c
  let g' (θ : Θ) (c : Fin m) : ℝ := ∑ ω, w θ ω * u θ ω c
  have hg (θ c) : Tendsto (fun N => g N θ c) atTop (𝓝 (g' θ c)) :=
    tendsto_finsetSum _ fun ω _ => (hv θ ω).mul_const _
  have hu0 (θ ω c) : 0 ≤ u θ ω c := (hu θ ω).1 c
  have hg0 (N θ c) : 0 ≤ g N θ c := sum_nonneg fun ω _ => mul_nonneg (hv0 N θ ω) (hu0 θ ω c)
  have hg0' (θ c) : 0 ≤ g' θ c := sum_nonneg fun ω _ => mul_nonneg (h0 θ ω) (hu0 θ ω c)
  -- error of the right side
  let r (N : ℕ) : ℝ := ∑ θ, z θ * ∑ c, (|g N θ c - g' θ c| + e N θ * g N θ c)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h2 : Tendsto r atTop (𝓝 (∑ θ, z θ * ∑ c, (|g' θ c - g' θ c| + 0 * g' θ c))) :=
      tendsto_finsetSum _ fun θ _ => (tendsto_finsetSum _ fun c _ =>
        ((hg θ c).sub_const _).abs.add ((he θ).mul (hg θ c))).const_mul _
    simpa using h2
  have hstep (N : ℕ) : ∑ θ, z θ * g N θ (a θ) ≤ F * (U + r N) := by
    obtain ⟨n,hn,hφ⟩ := realize (w:=v N) (hv0 N) (fun θ => rounded_total _ _ _)
      (fun θ ω => rounded_rational _ _ _ _)
    choose φ hφ using hφ
    obtain ⟨ρ,hρ⟩ := hF.2 n hn
    calc _ ≤ ∑ θ, z θ * (F * ∑ c, emitted (v N θ) ρ B c * g N θ c) :=
          sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
            (realized_guarantee (hφ θ) hρ (hu θ) (a θ)) (hz θ)
      _ = F * ∑ θ, z θ * ∑ c, emitted (v N θ) ρ B c * g N θ c := by
          rw [mul_sum]; exact sum_congr rfl fun θ _ => by ring
      _ ≤ F * (U + r N) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add_left (hU ρ) _)) hF.1
          unfold r
          rw [← sum_add_distrib]
          refine sum_le_sum fun θ _ => ?_
          rw [← mul_add,← sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) (hz θ)
          have h2 := emitted_near (w θ) (v N θ) ρ B c
          have h3 := emitted_nonneg (h0 θ) ρ B c
          have h4 : emitted (w θ) ρ B c ≤ 1 := by
            refine (sampled_mono (h0 θ) fun x => ?_).trans_eq (sampled_one (T:=T) (h1 θ))
            rw [← (ρ.output_lottery fun j => B (x j)).2]
            exact single_le_sum (fun c _ => (ρ.output_lottery fun j => B (x j)).1 c) (mem_univ c)
          have h5 := le_abs_self (g N θ c - g' θ c)
          have h6 := abs_nonneg (g N θ c - g' θ c)
          have h7 := mul_le_mul_of_nonneg_right h2 (hg0 N θ c)
          change _ ≤ emitted (w θ) ρ B c * g' θ c + _
          change _ ≤ (emitted (w θ) ρ B c + e N θ) * g N θ c at h7
          nlinarith
  have hl : Tendsto (fun N => ∑ θ, z θ * g N θ (a θ)) atTop (𝓝 (∑ θ, z θ * g' θ (a θ))) :=
    tendsto_finsetSum _ fun θ _ => (hg θ (a θ)).const_mul _
  have hR : Tendsto (fun N => F * (U + r N)) atTop (𝓝 (F * (U + 0))) :=
    (hr.const_add U).const_mul F
  rw [add_zero] at hR
  exact le_of_tendsto_of_tendsto' hl hR hstep

#print axioms JointRanks.Reading.real_guarantee
end JointRanks.Reading
