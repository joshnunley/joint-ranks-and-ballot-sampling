import Averaging

/-! A trial on a finite law, using the ballot charges after permutation
to candidate coordinates. The required reindexing equality is stated as
a hypothesis, so the cost and averaging arguments can be audited separately. -/
noncomputable section
namespace JointRanks
open Finset
variable {A Ω : Type} [Fintype A] [Fintype Ω]
    {p : Ω → ℝ} {f : ℕ → Ω → A → ℝ} {l m e J b : ℝ} {T D r n : ℕ}

def roundGain (m : ℝ) (p : Ω → ℝ) (f : ℕ → Ω → A → ℝ) (t : ℕ) (i : A) :=
  rounded m (avg p (f t) i)

def decomposition (l J : ℝ) (D r n : ℕ) (q f : A → ℝ) : Prop :=
  ∃ (xs : List ℝ) (y : ℕ → ℝ), xs.length = r ∧ (∀ x ∈ xs, 0 ≤ x) ∧
    (∀ i < n, 0 ≤ y i) ∧ (n:ℝ) ≤ J ∧
    (∑ i, l*q i * f i) = prefixCost 1 1 xs +
      tailCost ((r:ℝ)+1) (max (1-xs.sum) 0) n y (fun i => degreeAt D ((r:ℝ)+1+i))

theorem finite_trial (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (ht : 0 < T) (hl : 0 < l) (he : 0 ≤ e) (hm : m = Fintype.card A) (hm' : 1 ≤ m)
    (hj : 1 ≤ J) (hd : 0 < D) (hf : ∀ t ω i, 0 ≤ f t ω i ∧ f t ω i ≤ 1)
    (hc : ∀ t < T, ∀ ω, decomposition l J D r n
      (prob (weights (1/m) (roundGain m p f) t)) (f t ω))
    (hb : ∀ i, mean T (roundGain m p f) i + e ≤ b)
    (ha : ∃ i, b = mean T (roundGain m p f) i + e) :
    let y := trialMeasure l m (roundGain m p f)
    let P := lottery l b T y
    (∀ i, 0 ≤ P i) ∧ (∑ i, P i) = 1 ∧
    b ≤ V (allowance ((r:ℝ)+1) J D / 4)/l + 1/m + 2/m + m * Real.log m / T + e ∧
    ∀ u : Ω → A → ℝ, (∀ ω, (∑ i, u ω i) = 1) →
      (∀ t < T, ∀ a ω, u ω a - (∑ i, y t i * u ω i) ≤ f t ω a + e) →
      ∀ a, avg p u a ≤ (l + m * b) * ∑ i, P i * avg p u i := by
  have hm0 : 0 < m := by linarith
  have hg (t i) : 0 ≤ roundGain m p f t i := by
    obtain ⟨h,h',_⟩ := avg_rounded hp hs hm' (hf t) i
    exact h.trans h'
  have hg' (t i) : roundGain m p f t i ≤ 2 := (avg_rounded hp hs hm' (hf t) i).2.2.2
  let C := V (allowance ((r:ℝ)+1) J D / 4)
  have hcost (t : ℕ) (h : t < T) :
      (∑ i, prob (weights (1/m) (roundGain m p f) t) i * roundGain m p f t i) ≤ C/l + 1/m := by
    have hw := weight_pos (one_div_pos.mpr hm0) hg t
    obtain ⟨i,_⟩ := ha
    have hu := total_pos hw i
    refine round_price hp hs hm' (hf t) hl (fun i => (div_pos (hw i) hu).le) ?_ ?_
    · unfold prob
      rw [← sum_div,div_self hu.ne']
    intro ω
    obtain ⟨xs,y,hx,hx',hy,hm'',he'⟩ := hc t h ω
    rw [he']
    have hcost' := priced_ballot xs hx' hj hm'' hy hd
    dsimp only at hcost'
    rw [hx] at hcost'
    exact hcost'
  obtain ⟨h0,h1,h2,h3⟩ := trial_certificate ht hl he hm hm0 hg hg' hcost hb ha
  refine ⟨h0,h1,h2,?_⟩
  intro u hu h i
  apply h3 (avg p u) _ _ i
  · unfold avg
    rw [sum_comm]
    simp only [← mul_sum,hu,mul_one,hs]
  exact fun t ht' a => round_welfare hp hs hm' (hf t) u _ a (h t ht' a)

#print axioms finite_trial
end JointRanks
