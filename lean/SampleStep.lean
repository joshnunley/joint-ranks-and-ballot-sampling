import SampleChoice

/-! Compare regularized scores by an explicit upper bound valid for every
threshold. Keep the current threshold fixed for one update. -/
noncomputable section
namespace JointRanks
open Finset
variable {A : Type} [Fintype A] [Nonempty A] {K l θ : ℝ} {q y : A → ℝ}

def objective (K : ℝ) (q y : A → ℝ) := ∑ i, (y i*q i-chargeFee K (y i))
def dualValue (l : ℝ) (q : A → ℝ) (θ : ℝ) := l*θ + ∑ i, shadow (q i-θ)
def capital (K l : ℝ) (q : A → ℝ) := objective K q (predict K l q)

omit [Nonempty A] in
theorem at_threshold (hl : ∑ i, y i = l) (θ K : ℝ) (q : A → ℝ) :
    objective K q y = l*θ + ∑ i, (y i*(q i-θ)-chargeFee K (y i)) := by
  rw [← hl,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

omit [Nonempty A] in
theorem dual_bound (hK : 0 ≤ K) (hy : ∀ i, 0 ≤ y i) (hs : ∑ i, y i = l)
    (ht : ∀ i, q i-θ ≤ K) : objective K q y ≤ dualValue l q θ := by
  rw [at_threshold hs θ,dualValue]
  exact add_le_add_right (sum_le_sum (fun i _ => fee_bound hK (hy i) (ht i))) _

theorem attain (hK : 0 ≤ K) (hl : 0 < l) (q : A → ℝ) :
    capital K l q = dualValue l q (selected K l q).1 := by
  obtain ⟨_,hs,ht⟩ := selection hK hl q
  rw [capital,predict,at_threshold hs (selected K l q).1,dualValue]
  exact congrArg (_+·) (sum_congr rfl fun i _ =>
    fee_exact hK (ht i).1 (ht i).2.1 (ht i).2.2)

theorem maximizes (hK : 0 ≤ K) (hl : 0 < l) (q : A → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hs : ∑ i, y i = l) :
    objective K q y ≤ capital K l q := by
  rw [attain hK hl]
  exact dual_bound hK hy hs fun i => ((selection hK hl q).2.2 i).1

theorem capital_lower (hK : 0 ≤ K) (hl : 0 < l) (q : A → ℝ) (a : A) :
    l*q a ≤ capital K l q + l*K := by
  rw [attain hK hl,dualValue]
  have hs : 0 ≤ ∑ i, shadow (q i-(selected K l q).1) :=
    sum_nonneg fun _ _ => by unfold shadow; positivity
  linarith only [hs,mul_le_mul_of_nonneg_left ((selection hK hl q).2.2 a).1 hl.le]

theorem capital_zero (hK : 0 ≤ K) (hl : 0 < l) :
    capital K l (fun _ : A => 0) ≤ 0 := by
  obtain ⟨hy,hs,_⟩ := selection hK hl (fun _ : A => 0)
  exact (dual_bound (q:=fun _ : A => 0) (θ:=0) hK hy hs (fun i => by simpa using hK)).trans_eq
    (by simp [dualValue,shadow])

theorem shadow_move (x u : ℝ) :
    shadow (x+u) ≤ shadow x + (max x 0)*u + u^2/2 := by
  unfold shadow
  rcases le_total x 0 with h|h
  · rw [max_eq_right h]
    have hx : 0 ≤ max (x+u) 0 := le_max_right _ _
    rcases le_total 0 (x+u) with h'|h'
    · rw [max_eq_left h']
      nlinarith
    · rw [max_eq_right h']; nlinarith
  · rw [max_eq_left h]
    rcases le_total 0 (x+u) with h'|h'
    · rw [max_eq_left h']; linarith
    · rw [max_eq_right h']; nlinarith [sq_nonneg (x+u)]

/-- A nonzero increment starts below the linear part and cannot
move past the cap. Negative increments are allowed. -/
theorem capital_step (hK : 0 ≤ K) (hl : 0 < l) (q u : A → ℝ)
    (hu : ∀ i, u i ≠ 0 → predict K l q i < K ∧ predict K l q i + u i ≤ K) :
    capital K l (fun i => q i+u i) ≤ capital K l q +
      ∑ i, (predict K l q i * u i + (u i)^2/2) := by
  let θ := (selected K l q).1
  have ht (i) : q i-θ ≤ K ∧ max (q i-θ) 0 ≤ predict K l q i ∧
      (max (q i-θ) 0 = predict K l q i ∨ q i-θ = K) := (selection hK hl q).2.2 i
  have hθ (i) : q i + u i - θ ≤ K := by
    by_cases he : u i = 0
    · simpa only [he,add_zero] using (ht i).1
    linarith only [(hu i he).2,(ht i).2.1,le_max_left (q i-θ) (0:ℝ)]
  obtain ⟨hy,hs,_⟩ := selection hK hl (fun i => q i+u i)
  apply (dual_bound hK hy hs hθ).trans
  rw [attain hK hl q,dualValue,dualValue,add_assoc,← sum_add_distrib]
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  change shadow (q i+u i-θ) ≤ shadow (q i-θ) + _
  by_cases he : u i = 0
  · simp [he]
  have he' : max (q i-θ) 0 = predict K l q i :=
    (ht i).2.2.resolve_right (by
      intro he'
      linarith only [he',(hu i he).1,(ht i).2.1,le_max_left (q i-θ) (0:ℝ)])
  rw [show q i+u i-θ = q i-θ+u i by ring,← he',← add_assoc]
  exact shadow_move _ _

#print axioms dual_bound
#print axioms attain
#print axioms maximizes
#print axioms capital_lower
#print axioms capital_zero
#print axioms capital_step
end JointRanks
