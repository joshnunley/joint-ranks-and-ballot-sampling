import Reading
import Mathlib.Data.Rat.Cast.Order

/-! Finitely many rational laws on a finite set are uniform laws of voters in
electorates of one common size. -/
noncomputable section
namespace JointRanks.Reading
open Finset
variable {T : ℕ} {Ω Θ : Type} [Fintype Ω] [Fintype Θ] [DecidableEq Ω]

omit [DecidableEq Ω] in
theorem common_multiple {r : Θ → Ω → ℚ} (h0 : ∀ θ ω, 0 ≤ r θ ω) :
    ∃ D : ℕ, 0 < D ∧ ∀ θ ω, ∃ k : ℕ, (k:ℚ) = r θ ω * D := by
  refine ⟨∏ θ, ∏ ω, (r θ ω).den,prod_pos fun θ _ => prod_pos fun ω _ => (r θ ω).den_pos,
    fun θ ω => ?_⟩
  obtain ⟨e,he⟩ : (r θ ω).den ∣ ∏ θ, ∏ ω, (r θ ω).den :=
    (dvd_prod_of_mem (fun ω => (r θ ω).den) (mem_univ ω)).trans
      (dvd_prod_of_mem (fun θ => ∏ ω, (r θ ω).den) (mem_univ θ))
  refine ⟨(r θ ω).num.toNat * e,?_⟩
  rw [he]
  push_cast
  have h1 : (((r θ ω).num.toNat : ℕ) : ℚ) = (r θ ω).num := by
    have := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (h0 θ ω))
    exact_mod_cast this
  rw [h1,← mul_assoc,Rat.mul_den_eq_num]

/-- A map from voters that realizes the law w. -/
def Realizes {n : ℕ} (f : Fin n → Ω) (w : Ω → ℝ) : Prop :=
  ∀ ω, ((univ.filter fun i => f i = ω).card : ℝ) / n = w ω

theorem realize {w : Θ → Ω → ℝ} (h0 : ∀ θ ω, 0 ≤ w θ ω) (h1 : ∀ θ, ∑ ω, w θ ω = 1)
    (hr : ∀ θ ω, ∃ r : ℚ, (r:ℝ) = w θ ω) :
    ∃ n : ℕ, 0 < n ∧ ∀ θ, ∃ f : Fin n → Ω, Realizes f (w θ) := by
  choose r hr using hr
  obtain ⟨D,hD,hk⟩ := common_multiple (r:=r) fun θ ω => by
    have := h0 θ ω; rw [← hr] at this; exact_mod_cast this
  refine ⟨D,hD,fun θ => ?_⟩
  choose k hk using hk θ
  have hD' : (D:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hkR (ω) : (k ω : ℝ) = w θ ω * D := by rw [← hr]; exact_mod_cast hk ω
  have hsum : ∑ ω, k ω = D := by
    have : (∑ ω, (k ω : ℝ)) = D := by simp only [hkR,← sum_mul,h1,one_mul]
    exact_mod_cast this
  have hc : Fintype.card (Fin D) = Fintype.card (Σ ω, Fin (k ω)) := by simp [hsum]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun i => (e i).1,fun ω => ?_⟩
  have : (univ.filter fun i => (e i).1 = ω).card = k ω := by
    rw [← Fintype.card_fin (k ω),← card_univ (α:=Fin (k ω)),
      ← card_map (Function.Embedding.sigmaMk (β:=fun ω => Fin (k ω)) ω),← card_map e.toEmbedding]
    congr 1
    ext ⟨a,b⟩
    simp only [mem_map,mem_filter,mem_univ,true_and,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨i,hi,he⟩
      rw [he] at hi
      subst hi
      exact ⟨b,rfl⟩
    · rintro ⟨c,hc⟩
      exact ⟨e.symm ⟨a,b⟩,by simp [← hc],by simp⟩
  rw [this,hkR]
  field_simp

theorem Realizes.mean {n : ℕ} {f : Fin n → Ω} {w : Ω → ℝ} (h : Realizes f w) (φ : Ω → ℝ) :
    ∑ i, (1:ℝ)/n * φ (f i) = ∑ ω, w ω * φ ω := by
  have h1 (i : Fin n) : (1:ℝ)/n * φ (f i) = ∑ ω, if f i = ω then (1:ℝ)/n * φ ω else 0 := by simp
  simp only [h1]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,← h ω]
  ring

theorem Realizes.sampled {n : ℕ} {f : Fin n → Ω} {w : Ω → ℝ} (h : Realizes f w)
    (F : (Fin T → Ω) → ℝ) :
    Reading.sampled (fun _ : Fin n => (1:ℝ)/n) (fun x => F (f ∘ x)) = Reading.sampled w F := by
  classical
  have h1 (x : Fin T → Fin n) : F (f ∘ x) =
      ∑ y : Fin T → Ω, (∏ j, if f (x j) = y j then 1 else 0) * F y := by
    rw [sum_eq_single (f ∘ x)]
    · simp
    · intro y _ hy
      have : ∃ j, f (x j) ≠ y j := by
        by_contra hn
        push Not at hn
        exact hy (funext fun j => (hn j).symm)
      obtain ⟨j,hj⟩ := this
      rw [prod_eq_zero (mem_univ j) (if_neg hj),zero_mul]
    · simp
  simp only [h1]
  rw [sampled_sum univ fun (y : Fin T → Ω) x => (∏ j, if f (x j) = y j then 1 else 0) * F y]
  unfold Reading.sampled
  refine sum_congr rfl fun y _ => ?_
  have h2 := sampled_prod (p:=fun _ : Fin n => (1:ℝ)/n)
    (fun j i => if f i = y j then (1:ℝ) else 0)
  unfold Reading.sampled at h2
  simp only [← mul_assoc]
  rw [← sum_mul,h2]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [h.mean fun ω => if ω = y j then 1 else 0]
  simp

#print axioms JointRanks.Reading.realize
#print axioms JointRanks.Reading.Realizes.sampled
end JointRanks.Reading
