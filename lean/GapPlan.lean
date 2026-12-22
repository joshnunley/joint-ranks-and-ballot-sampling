import GapLimit
import ListDecay

/-! Rival weights for the copied elections. The leftover names carry nearly the
stationary weights of the optimal list. The names of a copy carry corrections
that follow the dependence between ranks inside the design. All ballot totals
are computed exactly here, in terms of the small mass κ. -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real JointRanks.Reading JointRanks.Stationary

/-- A design. Its regions have masses q, and own i lists the regions that carry
the name of the copy at rank i. The numbers ψ answer a unit change at rank J. -/
structure Design (J : ℕ) where
  Region : Type
  fin : Fintype Region
  own : ℕ → Region → Bool
  used : ℕ → Bool
  q : Region → ℝ
  ψ : ℕ → ℝ
  pull : ℝ
  q_nonneg : ∀ ω, 0 ≤ q ω
  own_used : ∀ i ω, own i ω = true → used i = true
  used_le : ∀ i, used i = true → i ≤ J
  ψ_used : ∀ i, used i = false → ψ i = 0
  ψ_zero : ψ 0 = 0
  used_zero : used 0 = true
  used_last : used J = true
  last_pos : 0 < J
  cell : ∀ i, used i = true → (∑ ω, if own i ω then q ω else 0) = 1/gap i
  own_part : ∀ i, (∑ ω, if own i ω then q ω * (∑ j ∈ range (J+1),
    if i ≤ j then (if own j ω then ψ j else 0) else 0) else 0) =
      if i = 0 then pull/gap 0 else if i = J then 1 else 0

attribute [instance] Design.fin

namespace Design
variable {J : ℕ} (δ : Design J) (r : ℕ) (κ μ τ : ℝ)

def dev (i : ℕ) (ω : δ.Region) : ℝ :=
  ∑ j ∈ range (J+1), if i ≤ j then (if δ.own j ω then δ.ψ j else 0) else 0

def flow (i : ℕ) : ℝ := ∑ ω, δ.q ω * δ.dev i ω
/-- Part of the flow that falls on regions with a leftover name at rank i. -/
def net (i : ℕ) : ℝ := ∑ ω, if δ.own i ω then 0 else δ.q ω * δ.dev i ω
def total : ℝ := ∑ ω, δ.q ω

/-- Weight per unit of utility along leftover names from rank i on. -/
def line (i : ℕ) : ℝ := gap i + κ^2*(μ*τ/2*δ.net i + if i = 0 then gap 0/2 else 0)
def lineTo (i : ℕ) : ℝ := if i < r then δ.line κ μ τ i else 0
def first (b : Bool) : ℝ :=
  (if b then (gap 0+μ*δ.pull)/(1+κ*gap 0) else gap 0 - μ*(1-τ*κ)*δ.pull) - δ.line κ μ τ 0
def turn (b : Bool) (j : ℕ) : ℝ :=
  tilt μ (τ*κ) b * δ.ψ j + if j = 0 then δ.first κ μ τ b else 0

def Y (j : ℕ) : ℝ := ((j:ℝ)+1) * (δ.lineTo r κ μ τ j - δ.lineTo r κ μ τ (j+1))
def X (b : Bool) (j : ℕ) : ℝ :=
  if δ.used j then δ.Y r κ μ τ j + ((j:ℝ)+1) * δ.turn κ μ τ b j else 0
/-- Regions of a copy, the added mass (true) and the rest (false). -/
abbrev Full := δ.Region ⊕ Bool
def owns (j : ℕ) : δ.Full → Bool
  | .inl ω => δ.own j ω
  | .inr b => b && decide (j = 0)
def p (b : Bool) : δ.Full → ℝ
  | .inl ω => κ * δ.q ω
  | .inr true => if b then κ^2 else 0
  | .inr false => 1 - κ * δ.total
def ν (i : ℕ) : ℝ := gap i - if δ.used i then κ else 0

abbrev Xr (b : Bool) (j : Fin r) : ℝ := δ.X r κ μ τ b j.val
abbrev Yr (j : Fin r) : ℝ := δ.Y r κ μ τ j.val
abbrev ownr (j : Fin r) : δ.Full → Bool := δ.owns j.val

theorem telescope (F : ℕ → ℝ) {i r : ℕ} (h : i ≤ r) :
    ∑ j ∈ range r, (if i ≤ j then F j - F (j+1) else 0) = F i - F r := by
  induction r, h using Nat.le_induction with
  | base => rw [sum_eq_zero fun j hj => if_neg (by have := mem_range.mp hj; omega)]; ring
  | succ r h ih => rw [sum_range_succ,ih,if_pos h]; ring

theorem owns_used (j : ℕ) (ω : δ.Full) (h : δ.owns j ω = true) : δ.used j = true := by
  rcases ω with ω | b
  · exact δ.own_used j ω h
  · simp only [owns,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.2]; exact δ.used_zero

theorem path_line {i : ℕ} (hi : i < r) (b : Bool) (ω : δ.Full) :
    path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i ω = δ.line κ μ τ i +
      ∑ j ∈ range r, if i ≤ j then (if δ.owns j ω then δ.turn κ μ τ b j else 0) else 0 := by
  have h1 : path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i ω =
      ∑ j ∈ range r, ((if i ≤ j then δ.lineTo r κ μ τ j - δ.lineTo r κ μ τ (j+1) else 0) +
        if i ≤ j then (if δ.owns j ω then δ.turn κ μ τ b j else 0) else 0) := by
    unfold path
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((if i ≤ j then δ.lineTo r κ μ τ j - δ.lineTo r κ μ τ (j+1) else 0) +
        if i ≤ j then (if δ.owns j ω then δ.turn κ μ τ b j else 0) else 0)) r]
    refine sum_congr rfl fun j _ => ?_
    have hj : ((j.val:ℝ)+1) ≠ 0 := by positivity
    by_cases hij : i ≤ j.val
    · simp only [hij,if_true]
      by_cases ho : δ.owns j.val ω = true
      · simp only [ho,if_true,Xr,X,δ.owns_used _ _ ho,Y]
        field_simp
      · simp only [ho,Yr,Y]
        field_simp; simp
    · simp [hij]
  rw [h1,sum_add_distrib,telescope _ hi.le]
  simp [lineTo,hi]

variable {r}

theorem ψ_far {j : ℕ} (h : J < j) : δ.ψ j = 0 := by
  refine δ.ψ_used j ?_
  by_contra hn
  have := δ.used_le j (by simpa using hn)
  omega

theorem path_region (hr : J < r) {i : ℕ} (hi : i < r) (b : Bool) (ω : δ.Region) :
    path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i (.inl ω) = δ.line κ μ τ i +
      tilt μ (τ*κ) b * δ.dev i ω +
      if i = 0 then (if δ.own 0 ω then δ.first κ μ τ b else 0) else 0 := by
  rw [δ.path_line r κ μ τ hi,add_assoc]
  congr 1
  have h1 (j : ℕ) : (if i ≤ j then (if δ.owns j (.inl ω) then δ.turn κ μ τ b j else 0) else 0) =
      tilt μ (τ*κ) b * (if i ≤ j then (if δ.own j ω then δ.ψ j else 0) else 0) +
      if j = 0 then (if i = 0 then (if δ.own 0 ω then δ.first κ μ τ b else 0) else 0) else 0 := by
    change (if i ≤ j then (if δ.own j ω then δ.turn κ μ τ b j else 0) else 0) = _
    unfold turn
    by_cases hj : j = 0
    · subst hj
      by_cases h0 : i = 0
      · subst h0; by_cases ho : δ.own 0 ω <;> simp [ho]
      · have : ¬ i ≤ 0 := by omega
        simp [h0]
    · by_cases hij : i ≤ j <;> by_cases ho : δ.own j ω <;> simp [hj,hij,ho]
  simp only [h1]
  rw [sum_add_distrib,← mul_sum]
  congr 1
  · congr 1
    unfold dev
    refine (sum_subset (range_mono (by omega)) fun j _ hj => ?_).symm
    rw [δ.ψ_far (by simpa using hj)]
    simp
  · rw [sum_ite_eq' (range r) 0,if_pos (mem_range.mpr (by omega))]

theorem path_added {i : ℕ} (hi : i < r) (b : Bool) :
    path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i (.inr true) = δ.line κ μ τ i +
      if i = 0 then δ.first κ μ τ b else 0 := by
  rw [δ.path_line r κ μ τ hi]
  congr 1
  have h1 (j : ℕ) : (if i ≤ j then (if δ.owns j (.inr true) then δ.turn κ μ τ b j else 0) else 0) =
      if j = 0 then (if i = 0 then δ.first κ μ τ b else 0) else 0 := by
    by_cases hj : j = 0
    · subst hj; by_cases h0 : i = 0 <;> simp [h0,owns,turn,δ.ψ_zero]
    · simp [hj,owns]
  simp only [h1]
  rw [sum_ite_eq' (range r) 0,if_pos (mem_range.mpr (by omega))]

theorem path_rest {i : ℕ} (hi : i < r) (b : Bool) :
    path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i (.inr false) = δ.line κ μ τ i := by
  rw [δ.path_line r κ μ τ hi]
  simp [owns]

theorem mass_false : mass (δ.p κ) false = 1 := by
  unfold mass
  rw [Fintype.sum_sum_type]
  simp only [p,Fintype.sum_bool,← mul_sum]
  simp [total]

theorem mass_true : mass (δ.p κ) true = 1 + κ^2 := by
  unfold mass
  rw [Fintype.sum_sum_type]
  simp only [p,Fintype.sum_bool,← mul_sum]
  simp only [if_true,total]
  ring

theorem net_split (i : ℕ) : δ.flow i = δ.net i +
    if i = 0 then δ.pull/gap 0 else if i = J then 1 else 0 := by
  rw [← δ.own_part i]
  unfold flow net dev
  rw [← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by split <;> simp

/-- Columns of the names of a copy. -/
theorem own_column (hκ : 0 ≤ κ) (hr : J < r) {i : ℕ} (hi : i < r) (b : Bool) :
    (∑ ω, if δ.owns i ω then δ.p κ b ω *
      path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i ω else 0) =
      if δ.used i then κ * (1 + (if i = 0 then 0 else κ^2*(μ*τ/2*δ.net i)/gap i) +
        if i = J then tilt μ (τ*κ) b else 0) else 0 := by
  have hg := gap_pos i
  have hg0 := gap_pos 0
  by_cases hu : δ.used i = true
  · rw [if_pos hu,Fintype.sum_sum_type]
    simp only [δ.path_region κ μ τ hr hi,Fintype.sum_bool,δ.path_added κ μ τ hi]
    have h1 : ∑ ω, (if δ.owns i (.inl ω) then δ.p κ b (.inl ω) * (δ.line κ μ τ i +
        tilt μ (τ*κ) b * δ.dev i ω +
        if i = 0 then (if δ.own 0 ω then δ.first κ μ τ b else 0) else 0) else 0) =
        κ * (δ.line κ μ τ i + if i = 0 then δ.first κ μ τ b else 0) *
          (∑ ω, if δ.own i ω then δ.q ω else 0) +
        κ * tilt μ (τ*κ) b * ∑ ω, if δ.own i ω then δ.q ω * δ.dev i ω else 0 := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      change (if δ.own i ω then κ * δ.q ω * _ else 0) = _
      by_cases ho : δ.own i ω = true
      · simp only [ho,if_true]
        by_cases h0 : i = 0
        · subst h0; simp only [ho,if_true]; ring
        · simp only [h0,if_false]; ring
      · simp [ho]
    rw [h1,δ.cell i hu]
    have h2 := δ.own_part i
    change (∑ ω, if δ.own i ω then δ.q ω * δ.dev i ω else 0) = _ at h2
    rw [h2]
    by_cases h0 : i = 0
    · subst h0
      have hJ : (0:ℕ) ≠ J := δ.last_pos.ne
      simp only [if_true,hJ,if_false,owns,decide_true,Bool.and_true,p,Bool.false_eq_true]
      have hk : 1 + κ*gap 0 ≠ 0 := by positivity
      cases b
      · simp only [first,tilt,Bool.false_eq_true,if_false]
        field_simp; ring
      · simp only [first,tilt,if_true]
        field_simp; ring
    · simp only [h0,if_false,owns,decide_false,Bool.and_false,Bool.false_eq_true]
      unfold line
      simp only [h0,if_false]
      split <;> field_simp <;> ring
  · rw [if_neg hu]
    refine sum_eq_zero fun ω _ => if_neg fun h => hu (δ.owns_used i ω h)

/-- Columns of the leftover names, before division by their number. -/
theorem off_column (hr : J < r) {i : ℕ} (hi : i < r) :
    mix (fun b => ∑ ω, if δ.owns i ω then 0 else δ.p κ b ω *
      path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i ω) =
      δ.line κ μ τ i * ((1 + if i = 0 then 0 else κ^2/2) - κ * if δ.used i then 1/gap i else 0) -
        κ^2*(μ*τ/2*δ.net i) := by
  have h1 (b) : (∑ ω, if δ.owns i ω then 0 else δ.p κ b ω *
      path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b i ω) =
      δ.line κ μ τ i * (1 - κ * ∑ ω, if δ.own i ω then δ.q ω else 0) +
        κ * tilt μ (τ*κ) b * δ.net i + if i = 0 then 0 else (if b then κ^2 else 0)*δ.line κ μ τ i := by
    rw [Fintype.sum_sum_type]
    simp only [δ.path_region κ μ τ hr hi,Fintype.sum_bool,δ.path_added κ μ τ hi,δ.path_rest κ μ τ hi]
    have h2 : ∑ ω, (if δ.owns i (.inl ω) then 0 else δ.p κ b (.inl ω) * (δ.line κ μ τ i +
        tilt μ (τ*κ) b * δ.dev i ω +
        if i = 0 then (if δ.own 0 ω then δ.first κ μ τ b else 0) else 0)) =
        κ * δ.line κ μ τ i * (δ.total - ∑ ω, if δ.own i ω then δ.q ω else 0) +
          κ * tilt μ (τ*κ) b * δ.net i := by
      unfold total net
      rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun ω _ => ?_
      change (if δ.own i ω then 0 else κ * δ.q ω * _) = _
      by_cases ho : δ.own i ω = true
      · simp [ho]
      · by_cases h0 : i = 0
        · subst h0; simp only [ho,Bool.false_eq_true,if_false,if_true]; ring
        · simp only [ho,h0,Bool.false_eq_true,if_false]; ring
    rw [h2]
    by_cases h0 : i = 0
    · subst h0; simp [owns,p]; ring
    · simp [owns,p,h0]; ring
  have h3 : (∑ ω, if δ.own i ω then δ.q ω else 0) = if δ.used i then 1/gap i else 0 := by
    by_cases hu : δ.used i = true
    · rw [if_pos hu,δ.cell i hu]
    · rw [if_neg hu]
      exact sum_eq_zero fun ω _ => if_neg fun h => hu (δ.own_used i ω h)
  simp only [h1,h3]
  unfold mix tilt
  by_cases h0 : i = 0
  · simp only [h0,if_true,Bool.false_eq_true,if_false]; ring
  · simp only [h0,Bool.false_eq_true,if_false,if_true]; ring

/-- Expected utility of the rivals. -/
theorem gain_eq (hκ : 0 ≤ κ) (hr : J < r) :
    mix (fun b => ∑ ω, δ.p κ b ω * path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b 0 ω) =
      gap 0 * (1+κ^2/2) - κ^3*(1/2+μ*τ*δ.net 0/(2*gap 0)) := by
  have hg0 := gap_pos 0
  have h0 : 0 < r := by omega
  have h1 (b) : ∑ ω, δ.p κ b ω * path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b 0 ω =
      κ + ∑ ω, if δ.owns 0 ω then 0 else δ.p κ b ω *
        path (δ.Xr r κ μ τ) (δ.Yr r κ μ τ) (δ.ownr r) b 0 ω := by
    have h2 := δ.own_column κ μ τ hκ hr h0 b
    rw [if_pos δ.used_zero,if_pos rfl,if_neg δ.last_pos.ne,add_zero,add_zero,mul_one] at h2
    refine Eq.trans ?_ (congrArg (· + _) h2)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun ω _ => by split <;> simp
  simp only [h1]
  rw [mix_add,δ.off_column κ μ τ hr h0]
  simp only [mix,if_true,δ.used_zero,line]
  field_simp
  ring

theorem abel (F : ℕ → ℝ) (r : ℕ) :
    ∑ j ∈ range (r+1), ((j:ℝ)+1) * gap j * (F j - F (j+1)) =
      gap 0 * F 0 - (∑ j ∈ range (r+1), if j = 0 then 0 else x (j+1) * F j) -
        ((r:ℝ)+1) * gap r * F (r+1) := by
  induction r with
  | zero => simp; ring
  | succ r ih =>
    rw [sum_range_succ,ih,sum_range_succ (n:=r+1),if_neg (Nat.succ_ne_zero r)]
    have h1 := left_gap (r+1)
    have h2 := left_gap r
    have h3 := left_succ (r+1)
    rw [h1,h2] at h3
    push_cast at h3 ⊢
    linear_combination F (r+1) * h3

theorem list_value (r : ℕ) : ∑ j ∈ range r, x (j+1) * gap j = V 0 - left r * gap r/2 := by
  induction r with
  | zero => rw [left_zero,gap_zero]; simp
  | succ r ih =>
    have hr : ((r:ℝ)+1) ≠ 0 := by positivity
    have h1 := gap_step r
    rw [div_eq_iff hr] at h1
    rw [sum_range_succ,ih,left_split r,left_gap,h1]
    ring

theorem flow_step (i : ℕ) : δ.flow i - δ.flow (i+1) = δ.ψ i/gap i := by
  have h1 (ω) : δ.dev i ω - δ.dev (i+1) ω = if δ.own i ω then δ.ψ i else 0 := by
    unfold dev
    rw [← sum_sub_distrib]
    have h2 (j : ℕ) : ((if i ≤ j then (if δ.own j ω then δ.ψ j else 0) else 0) -
        if i+1 ≤ j then (if δ.own j ω then δ.ψ j else 0) else 0) =
        if j = i then (if δ.own i ω then δ.ψ i else 0) else 0 := by
      by_cases h : j = i
      · subst h; simp
      · by_cases hij : i ≤ j
        · have : i+1 ≤ j := by omega
          simp [h,hij,this]
        · have : ¬ i+1 ≤ j := by omega
          simp [h,hij,this]
    simp only [h2]
    rw [sum_ite_eq']
    split
    · rfl
    · rename_i hi
      rw [δ.ψ_far (by simpa using hi)]; simp
  unfold flow
  rw [← sum_sub_distrib]
  simp only [← mul_sub,h1]
  by_cases hu : δ.used i = true
  · rw [div_eq_mul_one_div,← δ.cell i hu,mul_sum]
    exact sum_congr rfl fun ω _ => by split <;> ring
  · rw [δ.ψ_used i (by simpa using hu)]
    simp

theorem flow_far {i : ℕ} (hi : J < i) : δ.flow i = 0 := by
  unfold flow dev
  refine sum_eq_zero fun ω _ => ?_
  rw [sum_eq_zero fun j hj => if_neg (by have := mem_range.mp hj; omega),mul_zero]

/-- Second order part of the weight of the rivals. -/
def excess : ℝ := (gap 0^2 - (gap 0^2+gap 0*(μ*δ.pull))/(1+κ*gap 0))/2 + μ*τ/2*x (J+1) -
  κ*(gap 0+μ*τ*δ.net 0)/2

theorem load_eq (hκ : 0 ≤ κ) (hr : J < r) :
    κ * mix (fun b => ∑ i, δ.Xr r κ μ τ b i) + ∑ i : Fin r, δ.ν κ i.val * δ.Yr r κ μ τ i =
      V 0 + left r * gap r/2 + κ^2 * δ.excess κ μ τ := by
  have hg0 := gap_pos 0
  have h0 : 0 < r := by omega
  let t (j : ℕ) : ℝ := (δ.turn κ μ τ false j + δ.turn κ μ τ true j)/2
  have h1 : κ * mix (fun b => ∑ i, δ.Xr r κ μ τ b i) + ∑ i : Fin r, δ.ν κ i.val * δ.Yr r κ μ τ i =
      ∑ j ∈ range r, (((j:ℝ)+1) * gap j * (δ.lineTo r κ μ τ j - δ.lineTo r κ μ τ (j+1)) +
        κ * (((j:ℝ)+1) * t j)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ((j:ℝ)+1) * gap j *
      (δ.lineTo r κ μ τ j - δ.lineTo r κ μ τ (j+1)) + κ * (((j:ℝ)+1) * t j)) r]
    unfold mix
    rw [← sum_add_distrib,sum_div,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Xr,Yr,X,ν]
    by_cases hu : δ.used j.val = true
    · simp only [hu,if_true,Y,t]; ring
    · have hz : t j.val = 0 := by
        have hj : j.val ≠ 0 := fun h => hu (by rw [h]; exact δ.used_zero)
        simp [t,turn,hj,δ.ψ_used _ (by simpa using hu)]
      simp only [hu,hz,Y]; simp; ring
  have h2 : ∑ j ∈ range r, κ * (((j:ℝ)+1) * t j) = -(κ^2*(μ*τ/2)) *
      ∑ j ∈ range r, ((j:ℝ)+1) * gap j * (δ.flow j - δ.flow (j+1)) +
        κ * ((δ.first κ μ τ false + δ.first κ μ τ true)/2) := by
    have h3 (j : ℕ) : κ * (((j:ℝ)+1) * t j) = -(κ^2*(μ*τ/2)) *
        (((j:ℝ)+1) * gap j * (δ.flow j - δ.flow (j+1))) +
        if j = 0 then κ * ((δ.first κ μ τ false + δ.first κ μ τ true)/2) else 0 := by
      have hg := gap_pos j
      rw [δ.flow_step]
      by_cases hj : j = 0
      · subst hj; simp [t,turn,δ.ψ_zero]
      · simp only [t,turn,hj,if_false,tilt,if_true,Bool.false_eq_true]
        field_simp; ring
    rw [sum_congr rfl fun j _ => h3 j,sum_add_distrib,← mul_sum,sum_ite_eq' (range r) 0,
      if_pos (mem_range.mpr h0)]
  obtain ⟨s,rfl⟩ : ∃ s, r = s+1 := ⟨r-1,by omega⟩
  rw [h1,sum_add_distrib,h2,abel,abel,δ.flow_far (i:=s+1) hr]
  have h4 : δ.lineTo (s+1) κ μ τ (s+1) = 0 := by simp [lineTo]
  have h5 : δ.lineTo (s+1) κ μ τ 0 = δ.line κ μ τ 0 := by simp [lineTo]
  have h6 : ∑ j ∈ range (s+1), (if j = 0 then 0 else x (j+1) * δ.lineTo (s+1) κ μ τ j) =
      (∑ j ∈ range (s+1), x (j+1) * gap j) - x 1 * gap 0 + κ^2*(μ*τ/2) *
        ((∑ j ∈ range (s+1), if j = 0 then 0 else x (j+1) * δ.flow j) - x (J+1)) := by
    have e1 : ∑ j ∈ range (s+1), (if j = 0 then x 1 * gap 0 else 0) = x 1 * gap 0 := by
      rw [sum_ite_eq' (range (s+1)) 0,if_pos (mem_range.mpr h0)]
    have e2 : ∑ j ∈ range (s+1), (if j = J then x (J+1) else 0) = x (J+1) := by
      rw [sum_ite_eq' (range (s+1)) J,if_pos (mem_range.mpr hr)]
    rw [← e1,← e2,← sum_sub_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    rw [δ.net_split j]
    by_cases hz : j = 0
    · subst hz
      have : (0:ℕ) ≠ J := δ.last_pos.ne
      simp [this]
    · simp only [hz,if_false,lineTo,hj',if_true,line]
      by_cases hJ : j = J
      · subst hJ; simp only [if_true]; ring
      · simp only [hJ,if_false]; ring
  rw [h4,h5,h6,list_value,δ.net_split 0,if_pos rfl]
  have h7 := x_one
  have h8 := gap_zero
  have h9 : V 0 = gap 0/2 := by linarith
  rw [h7,h9]
  have hk : 1 + κ*gap 0 ≠ 0 := by positivity
  unfold first excess line
  simp only [if_true,Bool.false_eq_true,if_false]
  field_simp
  ring

#print axioms JointRanks.Rankings.Design.gain_eq
#print axioms JointRanks.Rankings.Design.load_eq
#print axioms JointRanks.Rankings.Design.own_column
#print axioms JointRanks.Rankings.Design.off_column
end Design
end JointRanks.Rankings
