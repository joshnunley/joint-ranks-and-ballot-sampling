import SampleRun

/-! Finite-horizon induction before the next draw. The welfare vector
is always the true population average. The score state can depend on
all previous draws. -/
noncomputable section
namespace JointRanks
open Finset
variable {m J : ℕ} [NeZero m] {η l : ℝ} {Ω A : Type}
    [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A]
    {b : Ω → Fin m ≃ A} {p : Ω → ℝ} {u : Ω → A → ℝ}

omit [Nonempty Ω] [Nonempty A] in
theorem fresh_shortfall (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hu : ∀ ω, agrees (b ω) (u ω)) (y : A → ℝ) (hy : ∀ i, 0 ≤ y i) (a : A) :
    avg p u a - ∑ i, y i * avg p u i ≤
      (∑ ω, p ω * sampleCharge J (b ω) y a) + missed m J := by
  have h := sum_le_sum (s:=univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (sample_shortfall (J:=J) (hu ω) hy a) (hp ω)
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,hs,one_mul] at h
  rw [avg_exchange]
  exact h

theorem sample_induction (hl : 0 < l) (hη : 0 < η) (h1 : η ≤ 1) (hJ : J ≤ m)
    (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hu : ∀ ω, agrees (b ω) (u ω)) (t : ℕ) (q : A → ℝ) (a : A) :
    l*q a + t * (l*η*(avg p u a - missed m J) - η*sampleValue η 1 J) ≤
      capital 1 l q + l + l*η*forecast b p J η l t q (avg p u) := by
  induction t generalizing q with
  | zero =>
    simpa [forecast,draws,earned,accumulated] using capital_lower zero_le_one hl q a
  | succ t ih =>
    let y := predict 1 l q
    let z (ω) := sampleCharge J (b ω) y a
    let A₀ := l*η*(avg p u a - missed m J) - η*sampleValue η 1 J
    let F (ω) := forecast b p J η l t (advance J η l q (b ω)) (avg p u)
    have hx (ω) : l*q a + l*η*z ω + t*A₀ ≤
        capital 1 l q + η*sampleValue η 1 J + l + l*η*F ω := by
      have hi := ih (advance J η l q (b ω))
      have hc := draw_cost hl hη h1 hJ q (b ω)
      change l*(q a + η*z ω) + t*A₀ ≤
        capital 1 l (advance J η l q (b ω)) + l + l*η*F ω at hi
      linarith only [hi,hc]
    have hx' (ω) : p ω * (l*q a+t*A₀) + l*η*(p ω*z ω) ≤
        p ω * (capital 1 l q + η*sampleValue η 1 J + l) + l*η*(p ω*F ω) := by
      linarith only [mul_le_mul_of_nonneg_left (hx ω) (hp ω)]
    have he := sum_le_sum (s:=univ) (fun ω _ => hx' ω)
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,
      hs,one_mul,one_mul] at he
    have hw : avg p u a - (∑ i, y i * avg p u i) ≤
        (∑ ω, p ω * z ω) + missed m J :=
      fresh_shortfall hp hs hu y (selection zero_le_one hl q).1 a
    rw [forecast_step hs,Nat.cast_add,Nat.cast_one]
    change l*q a + ((t:ℝ)+1)*A₀ ≤ capital 1 l q + l +
      l*η*((∑ i, y i * avg p u i) + ∑ ω, p ω * F ω)
    unfold A₀ at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left hw (mul_pos hl hη).le]

def padding (η l : ℝ) (m J T : ℕ) :=
  sampleValue η 1 J / l + 1/((T:ℝ)*η) + missed m J

theorem forecast_bound (hl : 0 < l) (hη : 0 < η) (h1 : η ≤ 1) (hJ : J ≤ m)
    {T : ℕ} (ht : 0 < T) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hu : ∀ ω, agrees (b ω) (u ω)) (a : A) :
    avg p u a ≤ forecast b p J η l T 0 (avg p u)/T + padding η l m J T := by
  have he := sample_induction hl hη h1 hJ hp hs hu T 0 a
  have h0 := capital_zero (A:=A) zero_le_one hl
  change capital 1 l (0 : A → ℝ) ≤ 0 at h0
  have hT : 0 < (T:ℝ) := by positivity
  have h : (T:ℝ) * l * η * avg p u a ≤
      l*η*forecast b p J η l T 0 (avg p u) +
      (T:ℝ)*η*sampleValue η 1 J + l + (T:ℝ)*l*η*missed m J := by
    simp only [Pi.zero_apply,mul_zero,zero_add] at he
    linarith only [he,h0]
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos hT hl) hη)).mp
  apply h.trans
  unfold padding
  exact le_of_eq (by field_simp; ring)

#print axioms fresh_shortfall
#print axioms sample_induction
#print axioms forecast_bound
end JointRanks
