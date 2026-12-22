import HeadRule

/-! Rules whose random questions are drawn separately for every ballot, and
splitting a sequence of draws into two groups. -/
noncomputable section
namespace JointRanks
open Finset

/-- The first K entries come from s and the others from s'. -/
def joined {Ω : Type} (K : ℕ) (s s' : ℕ → Ω) (i : ℕ) : Ω := if i < K then s i else s' (i-K)

theorem draws_split {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : Ω → ℝ) (K U : ℕ) (f : (ℕ → Ω) → ℝ) :
    draws p (K+U) f = draws p K fun s => draws p U fun s' => f (joined K s s') := by
  induction K generalizing f with
  | zero =>
    rw [Nat.zero_add,draws]
    congr 1
  | succ K ih =>
    rw [show K+1+U = K+U+1 by omega,draws,draws]
    refine sum_congr rfl fun ω _ => ?_
    rw [ih]
    congr 1
    congr 1
    funext s
    congr 1
    funext s'
    congr 1
    funext i
    cases i with
    | zero => simp [joined]
    | succ i => simp [joined]

theorem draws_mono {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (t : ℕ)
    {f g : (ℕ → Ω) → ℝ} (h : ∀ s, f s ≤ g s) : draws p t f ≤ draws p t g := by
  induction t generalizing f g with
  | zero => exact h _
  | succ t ih => exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ih fun s => h _) (hp ω)

theorem draws_plus {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} (t : ℕ)
    (f g : (ℕ → Ω) → ℝ) : draws p t (fun s => f s + g s) = draws p t f + draws p t g := by
  induction t generalizing f g with
  | zero => rfl
  | succ t ih => simp only [draws,ih,mul_add,sum_add_distrib]

theorem draws_scale {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} (t : ℕ) (c : ℝ)
    (f : (ℕ → Ω) → ℝ) : draws p t (fun s => c * f s) = c * draws p t f := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    simp only [draws,ih,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem draws_const {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} (hs : ∑ ω, p ω = 1) (t : ℕ)
    (c : ℝ) : draws p t (fun _ => c) = c := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [draws,ih,← sum_mul,hs,one_mul]

/-- Independence of a product over the draws. -/
theorem draws_prod {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} (t : ℕ) (g : Ω → ℝ) :
    draws p t (fun s => ∏ i ∈ range t, g (s i)) = (∑ ω, p ω * g ω)^t := by
  induction t with
  | zero => simp [draws]
  | succ t ih =>
    rw [draws,pow_succ',sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_assoc,← ih,← draws_scale t (g ω)]
    refine congrArg (fun f => p ω * draws p t f) (funext fun ds => ?_)
    rw [prod_range_succ',mul_comm]
    rfl

/-- Linearity for a sum over the draws. -/
theorem draws_total {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} (hs : ∑ ω, p ω = 1) (t : ℕ)
    (g : Ω → ℝ) : draws p t (fun s => ∑ i ∈ range t, g (s i)) = t * ∑ ω, p ω * g ω := by
  induction t with
  | zero => simp [draws]
  | succ t ih =>
    rw [draws]
    have h (ω : Ω) : draws p t (fun ds => ∑ i ∈ range (t+1), g (Nat.casesOn i ω ds)) =
        t * (∑ ω, p ω * g ω) + g ω := by
      rw [← ih,← draws_const hs t (g ω),← draws_plus]
      exact congrArg (draws p t ·) (funext fun ds => by
        rw [sum_range_succ']; rfl)
    simp only [h,mul_add,sum_add_distrib,← sum_mul,hs]
    push_cast; ring

namespace Reading
variable {T m : ℕ} {limit : Asked T m → Prop}

/-- Each ballot gets its own random set of questions. -/
theorem seeded_rule {Ξ : Type} [Fintype Ξ] (κ : Ξ → ℝ) (hκ : ∀ ξ, 0 ≤ κ ξ) (hs : ∑ ξ, κ ξ = 1)
    (R : Fin T → Ξ → Finset (Fin m)) (hR : ∀ ξ : Fin T → Ξ, limit fun j => R j (ξ j))
    (F : (Fin T → Ξ) → (Fin T → Ballot m) → Fin m → ℝ) (hF : ∀ ξ x, lottery (F ξ x))
    (hd : ∀ ξ x y, (∀ j, ∀ r ∈ R j (ξ j), x j r = y j r) → F ξ x = F ξ y) :
    ∃ r : Rule T m limit, r.Early ∧ ∀ (n : ℕ) (P : Fin n → Ballot m) (u : Fin n → Fin m → ℝ),
      earned r P u = sampled (T:=T) (fun z : Fin n × Ξ => (1:ℝ)/n * κ z.2) fun z =>
        ∑ c, F (fun j => (z j).2) (fun j => P (z j).1) c * welfare u c := by
  classical
  obtain ⟨r,he,hr⟩ := fixed_rule (T:=T) (m:=m) (limit:=limit) (I:=Fin T → Ξ)
    (fun ξ => ∏ j, κ (ξ j)) (fun ξ => prod_nonneg fun j _ => hκ _)
    (by rw [← Fintype.prod_sum fun (_ : Fin T) ξ => κ ξ]; simp [hs])
    (fun ξ j => R j (ξ j)) hR F hF hd
  refine ⟨r,he,fun n P u => ?_⟩
  unfold earned sampled
  rw [← (Equiv.arrowProdEquivProdArrow (Fin T) (fun _ => Fin n) (fun _ => Ξ)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [hr,Equiv.arrowProdEquivProdArrow,Equiv.coe_fn_symm_mk,prod_mul_distrib,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ξ _ => sum_congr rfl fun c _ => ?_
  simp only [Function.comp_def]
  ring

#print axioms JointRanks.Reading.seeded_rule
end Reading
#print axioms JointRanks.draws_split
#print axioms JointRanks.draws_prod
#print axioms JointRanks.draws_total
end JointRanks
