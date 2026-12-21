import SampleExpected

/-! Output on an actual sequence of ballots. Welfare is averaged over
fresh draws before comparison with a fixed candidate. -/
noncomputable section
namespace JointRanks
open Finset Real
variable {m J T : ℕ} [NeZero m] {η l : ℝ} {Ω : Type}
    [Fintype Ω] [Nonempty Ω] {b : Ω → Equiv.Perm (Fin m)}
    {p : Ω → ℝ} {u : Ω → Fin m → ℝ}

def samplePrice (m J T : ℕ) (η l : ℝ) := l + m * padding η l m J T

def sampleLottery (J T : ℕ) (η l : ℝ) (s : ℕ → Equiv.Perm (Fin m)) (i : Fin m) :=
  (accumulated J η l T 0 s i / (T:ℝ) + padding η l m J T) / samplePrice m J T η l

theorem lottery_reads (η l : ℝ) (s s' : ℕ → Equiv.Perm (Fin m))
    (h : ∀ k < T, ∀ i : Fin m, i.val < J → s k i = s' k i) :
    sampleLottery J T η l s = sampleLottery J T η l s' := by
  funext i
  rw [sampleLottery,sampleLottery,reads_prefix η l T 0 s s' h]

theorem sample_normalized (hl : 0 < l) (ht : 0 < T)
    (hβ : 0 ≤ padding η l m J T) (s : ℕ → Equiv.Perm (Fin m)) :
    (∀ i, 0 ≤ sampleLottery J T η l s i) ∧ ∑ i, sampleLottery J T η l s i = 1 := by
  have hP : 0 < samplePrice m J T η l := by unfold samplePrice; positivity
  obtain ⟨hn,he⟩ := accumulated_mass hl J η T 0 s
  refine ⟨fun i => div_nonneg (add_nonneg (div_nonneg (hn i) (by positivity)) hβ) hP.le,?_⟩
  unfold sampleLottery
  rw [← sum_div,sum_add_distrib,← sum_div,he,mul_div_cancel_left₀ _ (by positivity),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact div_self hP.ne'

theorem sample_welfare (hl : 0 < l) (hη : 0 < η) (h1 : η ≤ 1)
    (hJ : J ≤ m) (ht : 0 < T) (hβ : 0 ≤ padding η l m J T)
    (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hu : ∀ ω, agrees (b ω) (u ω)) (a : Fin m) :
    avg p u a ≤ samplePrice m J T η l *
      draws p T (fun ds => ∑ i, sampleLottery J T η l (b ∘ ds) i * avg p u i) := by
  have hw : ∑ i, avg p u i = 1 := by
    unfold avg
    rw [sum_comm]
    simp only [← mul_sum,fun ω => (hu ω).2.1,mul_one,hs]
  have hP : 0 < samplePrice m J T η l := by unfold samplePrice; positivity
  have hf (ds) : samplePrice m J T η l *
      (∑ i, sampleLottery J T η l (b ∘ ds) i * avg p u i) + 0 =
      (1/T)*earned J η l T 0 (avg p u) (b ∘ ds) + padding η l m J T := by
    unfold sampleLottery earned
    simp only [div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,← mul_sum,hw,
      mul_one,mul_div_cancel₀ _ hP.ne',add_zero]
    ring
  apply (forecast_bound hl hη h1 hJ ht hp hs hu a).trans
  rw [← add_zero (samplePrice m J T η l * draws p T _),← draws_affine hs]
  simp_rw [hf]
  rw [draws_affine hs]
  unfold forecast
  exact le_of_eq (by ring)

def sampleScale (m J : ℕ) (η : ℝ) := √((m:ℝ) * sampleValue η 1 J)

theorem finite_sample (hη : 0 < η) (h1 : η ≤ 1) (hj : 0 < J) (hJ : J ≤ m)
    (ht : 0 < T) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) :
    let l := sampleScale m J η
    let P := sampleLottery (m:=m) J T η l
    (∀ s, (∀ i, 0 ≤ P s i) ∧ ∑ i, P s i = 1) ∧
    (∀ s s', (∀ k < T, ∀ i : Fin m, i.val < J → s k i = s' k i) → P s = P s') ∧
    ∀ u : Ω → Fin m → ℝ, (∀ ω, agrees (b ω) (u ω)) →
      ∀ a, avg p u a ≤ (2*l + m/((T:ℝ)*η) + m * missed m J) *
        draws p T (fun ds => ∑ i, P (b ∘ ds) i * avg p u i) := by
  let l := sampleScale m J η
  have hv : 0 < sampleValue η 1 J := by
    cases J with
    | zero => omega
    | succ n => exact sample_positive (by decide) n
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hl : 0 < l := sqrt_pos.mpr (mul_pos hm hv)
  have he : 0 ≤ missed m J := by unfold missed; split <;> positivity
  have hb : 0 ≤ padding η l m J T := by unfold padding; positivity
  have heq : samplePrice m J T η l = 2*l + m/((T:ℝ)*η) + m * missed m J := by
    have hv' : (m:ℝ) * (sampleValue η 1 J / l) = l := by
      rw [← mul_div_assoc,div_eq_iff hl.ne',← sq]
      exact (sq_sqrt (mul_pos hm hv).le).symm
    rw [samplePrice,padding,mul_add,mul_add,hv']
    ring
  refine ⟨sample_normalized hl ht hb,fun s s' => lottery_reads η l s s',fun u hu a => ?_⟩
  have h := sample_welfare hl hη h1 hJ ht hb hp hs hu a
  rw [heq] at h
  exact h

#print axioms lottery_reads
#print axioms sample_normalized
#print axioms sample_welfare
#print axioms finite_sample
end JointRanks
