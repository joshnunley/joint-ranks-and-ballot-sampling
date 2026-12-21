import SampleDraw

/-! Finite product expectation by repeated summation. A draw stream is
only a convenient type for indexing a run. Its first T entries suffice.
The fixed continuation at depth zero never affects the output. -/
noncomputable section
namespace JointRanks
open Finset
variable {m J : ℕ} [NeZero m] {η l : ℝ}
    {Ω A : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A] {p : Ω → ℝ}

def draws (p : Ω → ℝ) : ℕ → ((ℕ → Ω) → ℝ) → ℝ
  | 0, f => f (fun _ => Classical.arbitrary Ω)
  | t+1, f => ∑ ω, p ω * draws p t (fun ds => f (fun i => Nat.casesOn i ω ds))

theorem draws_affine (hs : ∑ ω, p ω = 1) (t : ℕ) (f : (ℕ → Ω) → ℝ) (c z : ℝ) :
    draws p t (fun ds => c*f ds+z) = c*draws p t f+z := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [draws,draws]
    have he (ω : Ω) : draws p t (fun ds => c * f (fun i => Nat.casesOn i ω ds)+z) =
        c * draws p t (fun ds => f (fun i => Nat.casesOn i ω ds))+z := ih _
    simp only [he,mul_add,sum_add_distrib,← sum_mul,hs,one_mul]
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => by ring

theorem draws_add (hs : ∑ ω, p ω = 1) (t : ℕ) (f : (ℕ → Ω) → ℝ) (z : ℝ) :
    draws p t (fun ds => z + f ds) = z + draws p t f := by
  simpa only [one_mul,add_comm z] using draws_affine hs t f 1 z

def accumulated (J : ℕ) (η l : ℝ) :
    ℕ → (A → ℝ) → (ℕ → Fin m ≃ A) → A → ℝ
  | 0, _, _, _ => 0
  | t+1, q, stream, i => predict 1 l q i +
      accumulated J η l t (advance J η l q (stream 0)) (fun s => stream (s+1)) i

theorem accumulated_mass (hl : 0 < l) (J : ℕ) (η : ℝ) (t : ℕ) (q : A → ℝ)
    (stream : ℕ → Fin m ≃ A) :
    (∀ i, 0 ≤ accumulated J η l t q stream i) ∧
      (∑ i, accumulated J η l t q stream i) = t*l := by
  induction t generalizing q stream with
  | zero => simp [accumulated]
  | succ t ih =>
    obtain ⟨hy,hs,_⟩ := selection zero_le_one hl q
    obtain ⟨hn,he⟩ := ih (advance J η l q (stream 0)) (fun s => stream (s+1))
    refine ⟨fun i => add_nonneg (hy i) (hn i),?_⟩
    simp only [accumulated,sum_add_distrib,he,predict,hs,Nat.cast_add,Nat.cast_one]
    ring

theorem reads_prefix (η l : ℝ) (t : ℕ) (q : A → ℝ) (s t' : ℕ → Fin m ≃ A)
    (h : ∀ k < t, ∀ i : Fin m, i.val < J → s k i = t' k i) :
    accumulated J η l t q s = accumulated J η l t q t' := by
  induction t generalizing q s t' with
  | zero => rfl
  | succ t ih =>
    have ha : advance J η l q (s 0) = advance J η l q (t' 0) := by
      funext i
      rw [advance,advance,sample_reads (h 0 (by omega))]
    have he := ih (advance J η l q (t' 0)) (fun i => s (i+1))
      (fun i => t' (i+1)) (fun k hk => h (k+1) (by omega))
    funext i
    rw [accumulated,accumulated,ha,he]

def earned (J : ℕ) (η l : ℝ) (t : ℕ) (q w : A → ℝ) (s : ℕ → Fin m ≃ A) :=
  ∑ i, accumulated J η l t q s i * w i

def forecast (b : Ω → Fin m ≃ A) (p : Ω → ℝ) (J : ℕ) (η l : ℝ)
    (t : ℕ) (q w : A → ℝ) :=
  draws p t (fun ds => earned J η l t q w (b ∘ ds))

theorem forecast_step (hs : ∑ ω, p ω = 1) (b : Ω → Fin m ≃ A)
    (J : ℕ) (η l : ℝ) (t : ℕ) (q w : A → ℝ) :
    forecast b p J η l (t+1) q w = (∑ i, predict 1 l q i * w i) +
      ∑ ω, p ω * forecast b p J η l t (advance J η l q (b ω)) w := by
  let immediate := ∑ i, predict 1 l q i * w i
  have he (ω : Ω) :
      draws p t (fun ds => earned J η l (t+1) q w (b ∘ (fun i => Nat.casesOn i ω ds))) =
        immediate + forecast b p J η l t (advance J η l q (b ω)) w := by
    unfold forecast
    rw [← draws_add hs]
    congr 1
    funext ds
    simp only [earned,accumulated,add_mul,sum_add_distrib]
    rfl
  rw [forecast,draws]
  simp only [he,mul_add,sum_add_distrib,← sum_mul,hs,one_mul,immediate]

#print axioms draws_affine
#print axioms accumulated_mass
#print axioms reads_prefix
#print axioms forecast_step
end JointRanks
