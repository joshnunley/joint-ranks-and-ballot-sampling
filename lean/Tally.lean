import SeedRule
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Sums along a chain driven by independent draws, and functions of many independent
draws that change little with each of them. -/
noncomputable section
namespace JointRanks
open Finset Real
variable {Ω X : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ}

/-- Sum of h along the chain with the given step. -/
def tally (step : X → Ω → X) (h : X → Ω → ℝ) : ℕ → X → (ℕ → Ω) → ℝ
  | 0, _, _ => 0
  | t+1, x, s => h x (s 0)+tally step h t (step x (s 0)) (fun k => s (k+1))

theorem draws_first (hs : ∑ ω, p ω = 1) (t : ℕ) (g : Ω → ℝ) (f : Ω → (ℕ → Ω) → ℝ) :
    draws p (t+1) (fun s => g (s 0)+f (s 0) fun k => s (k+1)) =
      ∑ ω, p ω*(g ω+draws p t (f ω)) := by
  rw [draws]
  refine sum_congr rfl fun ω _ => ?_
  rw [← draws_add hs]
  rfl

variable {step : X → Ω → X}

omit [Fintype Ω] [Nonempty Ω] in
theorem tally_le {h h' : X → Ω → ℝ} {Q : X → Prop} (hQ : ∀ x ω, Q x → Q (step x ω))
    (hh : ∀ x ω, Q x → h x ω ≤ h' x ω) (t : ℕ) {x : X} (hx : Q x) (s : ℕ → Ω) :
    tally step h t x s ≤ tally step h' t x s := by
  induction t generalizing x s with
  | zero => exact le_rfl
  | succ t ih => exact add_le_add (hh _ _ hx) (ih (hQ _ _ hx) _)

omit [Fintype Ω] [Nonempty Ω] in
theorem tally_affine (h h' : X → Ω → ℝ) (c c' e : ℝ) (t : ℕ) (x : X) (s : ℕ → Ω) :
    tally step (fun x ω => c*h x ω+c'*h' x ω+e) t x s =
      c*tally step h t x s+c'*tally step h' t x s+t*e := by
  induction t generalizing x s with
  | zero => simp [tally]
  | succ t ih => rw [tally,ih,tally,tally]; push_cast; ring

/-- Means of sums are compared through conditional means. -/
theorem tally_mean_le (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) {h h' : X → Ω → ℝ} {Q : X → Prop}
    (hQ : ∀ x ω, Q x → Q (step x ω)) (h0 : ∀ x, Q x → ∑ ω, p ω*h x ω ≤ ∑ ω, p ω*h' x ω) (t : ℕ)
    {x : X} (hx : Q x) : draws p t (tally step h t x) ≤ draws p t (tally step h' t x) := by
  induction t generalizing x with
  | zero => exact le_rfl
  | succ t ih =>
    have h1 := draws_first hs t (h x) fun ω => tally step h t (step x ω)
    have h2 := draws_first hs t (h' x) fun ω => tally step h' t (step x ω)
    refine h1.trans_le (le_trans ?_ h2.symm.le)
    simp only [mul_add,sum_add_distrib]
    exact add_le_add (h0 x hx) (sum_le_sum fun ω _ =>
      mul_le_mul_of_nonneg_left (ih (hQ _ _ hx)) (hp ω))

omit [Fintype Ω] [Nonempty Ω] in
theorem tally_const (c : ℝ) (t : ℕ) (x : X) (s : ℕ → Ω) : tally step (fun _ _ => c) t x s = t*c := by
  induction t generalizing x s with
  | zero => simp [tally]
  | succ t ih => rw [tally,ih]; push_cast; ring

omit [Fintype Ω] [Nonempty Ω] in
/-- A bound by telescoping. -/
theorem tally_pot {h : X → Ω → ℝ} {Q : X → Prop} (hQ : ∀ x ω, Q x → Q (step x ω)) (f : X → ℝ)
    (hf : ∀ x, Q x → 0 ≤ f x) (hh : ∀ x ω, Q x → h x ω+f (step x ω) ≤ f x) (t : ℕ) {x : X}
    (hx : Q x) (s : ℕ → Ω) : tally step h t x s ≤ f x := by
  induction t generalizing x s with
  | zero => exact hf x hx
  | succ t ih =>
    have h1 := ih (hQ x (s 0) hx) fun k => s (k+1)
    have h2 := hh x (s 0) hx
    rw [tally]; linarith

omit [Fintype Ω] [Nonempty Ω] in
/-- A convex function at the average state is at most its average. -/
theorem tally_jensen {A : Type} {step : (A → ℝ) → Ω → A → ℝ} {D : Set (A → ℝ)} {f : (A → ℝ) → ℝ}
    (hf : ConvexOn ℝ D f) (hD : ∀ x ω, x ∈ D → step x ω ∈ D) (t : ℕ) {x : A → ℝ} (hx : x ∈ D)
    (s : ℕ → Ω) :
    (fun c => tally step (fun x _ => x c) (t+1) x s/((t+1:ℕ):ℝ)) ∈ D ∧
      f (fun c => tally step (fun x _ => x c) (t+1) x s/((t+1:ℕ):ℝ)) ≤
        tally step (fun x _ => f x) (t+1) x s/((t+1:ℕ):ℝ) := by
  induction t generalizing x s with
  | zero => simpa [tally] using hx
  | succ t ih =>
    obtain ⟨h1,h2⟩ := ih (hD x (s 0) hx) fun k => s (k+1)
    set y : A → ℝ := fun c => tally step (fun x _ => x c) (t+1) (step x (s 0)) (fun k => s (k+1))/
      ((t+1:ℕ):ℝ) with hy
    have e : (fun c => tally step (fun x _ => x c) (t+1+1) x s/((t+1+1:ℕ):ℝ)) =
        (1/((t+1+1:ℕ):ℝ))•x+(((t+1:ℕ):ℝ)/((t+1+1:ℕ):ℝ))•y := by
      funext c
      rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hy]
      dsimp only
      rw [tally]
      field_simp
    have ha : (0:ℝ) ≤ 1/((t+1+1:ℕ):ℝ) := by positivity
    have hb : (0:ℝ) ≤ ((t+1:ℕ):ℝ)/((t+1+1:ℕ):ℝ) := by positivity
    have hab : 1/((t+1+1:ℕ):ℝ)+((t+1:ℕ):ℝ)/((t+1+1:ℕ):ℝ) = 1 := by
      rw [← add_div,div_eq_one_iff_eq (by positivity)]; push_cast; ring
    rw [e]
    refine ⟨hf.1 hx h1 ha hb hab,(hf.2 hx h1 ha hb hab).trans ?_⟩
    rw [smul_eq_mul,smul_eq_mul,tally]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 hb)).trans_eq ?_
    field_simp

/-- Centered terms have mean zero. -/
theorem tally_zero (hs : ∑ ω, p ω = 1) {ξ : X → Ω → ℝ} {Q : X → Prop}
    (hQ : ∀ x ω, Q x → Q (step x ω)) (h0 : ∀ x, Q x → ∑ ω, p ω*ξ x ω = 0) (t : ℕ) {x : X} (hx : Q x) :
    draws p t (tally step ξ t x) = 0 := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    have h1 := draws_first hs t (ξ x) fun ω => tally step ξ t (step x ω)
    refine h1.trans ?_
    simp only [ih (hQ _ _ hx),add_zero]
    exact h0 x hx

/-- The variance of a centered sum is the sum of the variances. -/
theorem tally_square (hs : ∑ ω, p ω = 1) {ξ : X → Ω → ℝ} {Q : X → Prop}
    (hQ : ∀ x ω, Q x → Q (step x ω)) (h0 : ∀ x, Q x → ∑ ω, p ω*ξ x ω = 0) (t : ℕ) {x : X} (hx : Q x) :
    draws p t (fun s => tally step ξ t x s^2) = draws p t (tally step (fun x ω => ξ x ω^2) t x) := by
  induction t generalizing x with
  | zero => simp [draws,tally]
  | succ t ih =>
    have h1 := draws_first hs t (fun ω => ξ x ω^2) fun ω => tally step (fun x ω => ξ x ω^2) t (step x ω)
    refine Eq.trans ?_ h1.symm
    rw [draws]
    refine sum_congr rfl fun ω _ => congrArg _ ?_
    rw [← ih (hQ _ _ hx)]
    have e : (fun ds : ℕ → Ω => tally step ξ (t+1) x (fun i => Nat.casesOn i ω ds)^2) =
        fun ds => (ξ x ω^2+2*ξ x ω*tally step ξ t (step x ω) ds)+tally step ξ t (step x ω) ds^2 := by
      funext ds
      change (ξ x ω+tally step ξ t (step x ω) ds)^2 = _
      ring
    rw [e,draws_plus,draws_add hs,draws_scale,tally_zero hs hQ h0 t (hQ _ _ hx),mul_zero,add_zero]

/-- The mean of the absolute value is at most the root of the mean square. -/
theorem draws_abs (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) (t : ℕ) (f : (ℕ → Ω) → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (h : draws p t (fun s => f s^2) ≤ b^2) : draws p t (fun s => |f s|) ≤ b := by
  rcases hb.eq_or_lt with h0 | h0
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : draws p t (fun s => |f s|) ≤ draws p t fun s => ε+1/(4*ε)*f s^2 :=
      draws_mono hp t fun s => by
        rw [← sq_abs (f s)]
        have : 0 ≤ (|f s|-2*ε)^2/(4*ε) := by positivity
        have e : (|f s|-2*ε)^2/(4*ε) = ε+1/(4*ε)*|f s|^2-|f s| := by field_simp; ring
        linarith
    rw [draws_add hs,draws_scale] at h1
    rw [← h0] at h ⊢
    have : 1/(4*ε)*draws p t (fun s => f s^2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simpa using h)
    linarith
  · have h1 : draws p t (fun s => |f s|) ≤ draws p t fun s => b/2+1/(2*b)*f s^2 :=
      draws_mono hp t fun s => by
        rw [← sq_abs (f s)]
        have : 0 ≤ (|f s|-b)^2/(2*b) := by positivity
        have e : (|f s|-b)^2/(2*b) = b/2+1/(2*b)*|f s|^2-|f s| := by field_simp; ring
        linarith
    rw [draws_add hs,draws_scale] at h1
    have h2 : 1/(2*b)*draws p t (fun s => f s^2) ≤ 1/(2*b)*b^2 :=
      mul_le_mul_of_nonneg_left h (by positivity)
    have h3 : 1/(2*b)*b^2 = b/2 := by field_simp
    linarith

/-- The part of a centered sum above zero is small on average. -/
theorem tally_abs (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) {ξ : X → Ω → ℝ} {Q : X → Prop}
    (hQ : ∀ x ω, Q x → Q (step x ω)) (h0 : ∀ x, Q x → ∑ ω, p ω*ξ x ω = 0) (t : ℕ) {x : X} (hx : Q x)
    {b : ℝ} (hb : 0 ≤ b) (h : draws p t (tally step (fun x ω => ξ x ω^2) t x) ≤ b^2) :
    draws p t (fun s => |tally step ξ t x s|) ≤ b :=
  draws_abs hp hs t _ hb (by rw [tally_square hs hQ h0 t hx]; exact h)

theorem exp_small {x : ℝ} (h : |x| ≤ 1) : exp x ≤ 1+x+x^2 := by
  have := (abs_le.mp (abs_exp_sub_one_sub_id_le h)).2
  linarith

/-- Exponential moment of a function that changes by at most J when one draw changes. -/
theorem draws_exp (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) {J κ : ℝ} (hκ : 0 ≤ κ) (hJ : κ*J ≤ 1)
    (t : ℕ) (f : (ℕ → Ω) → ℝ)
    (hf : ∀ k < t, ∀ s s' : ℕ → Ω, (∀ i, i ≠ k → s i = s' i) → |f s-f s'| ≤ J) :
    draws p t (fun s => exp (κ*(f s-draws p t f))) ≤ exp (t*(κ*J)^2) := by
  induction t generalizing f with
  | zero => simp [draws]
  | succ t ih =>
    let g (ω : Ω) : ℝ := draws p t fun ds => f fun i => Nat.casesOn i ω ds
    have hg (ω ω' : Ω) : |g ω-g ω'| ≤ J := by
      have h1 (ω ω' : Ω) : g ω ≤ g ω'+J := by
        have h2 : g ω ≤ draws p t fun ds => J+f fun i => Nat.casesOn i ω' ds :=
          draws_mono hp t fun ds => by
            have := (abs_le.mp (hf 0 (Nat.succ_pos t) (fun i => Nat.casesOn i ω ds)
              (fun i => Nat.casesOn i ω' ds) fun i hi => by cases i with
                | zero => exact absurd rfl hi
                | succ i => rfl)).2
            linarith
        rw [draws_add hs] at h2
        linarith
      exact abs_le.mpr ⟨by linarith [h1 ω' ω],by linarith [h1 ω ω']⟩
    have e : draws p (t+1) f = ∑ ω, p ω*g ω := rfl
    set E := ∑ ω, p ω*g ω with hE
    have hdev (ω : Ω) : |g ω-E| ≤ J := by
      have h1 : g ω-E = ∑ ω', p ω'*(g ω-g ω') := by
        simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]; rfl
      rw [h1]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ ω', p ω'*J := sum_le_sum fun ω' _ => by
            rw [abs_mul,abs_of_nonneg (hp ω')]
            exact mul_le_mul_of_nonneg_left (hg ω ω') (hp ω')
        _ = J := by rw [← sum_mul,hs,one_mul]
    rw [draws,e]
    have h2 (ω : Ω) : draws p t (fun ds => exp (κ*((fun s => f s) (fun i => Nat.casesOn i ω ds)-E))) ≤
        exp (κ*(g ω-E))*exp (t*(κ*J)^2) := by
      have h3 := ih (fun ds => f fun i => Nat.casesOn i ω ds) fun k hk s s' h =>
        hf (k+1) (by omega) _ _ fun i hi => by cases i with
          | zero => rfl
          | succ i => exact h i fun h4 => hi (by omega)
      have e2 : (fun ds : ℕ → Ω => exp (κ*((fun s => f s) (fun i => Nat.casesOn i ω ds)-E))) =
          fun ds => exp (κ*(g ω-E))*exp (κ*((f fun i => Nat.casesOn i ω ds)-g ω)) := by
        funext ds; rw [← exp_add]; congr 1; ring
      rw [e2,draws_scale]
      exact mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h2 ω) (hp ω)).trans ?_
    have h4 : ∑ ω, p ω*exp (κ*(g ω-E)) ≤ exp ((κ*J)^2) := by
      have h5 (ω : Ω) : exp (κ*(g ω-E)) ≤ 1+κ*(g ω-E)+(κ*J)^2 := by
        have h6 : |κ*(g ω-E)| ≤ κ*J := by
          rw [abs_mul,abs_of_nonneg hκ]; exact mul_le_mul_of_nonneg_left (hdev ω) hκ
        refine (exp_small (h6.trans hJ)).trans ?_
        have := pow_le_pow_left₀ (abs_nonneg _) h6 2
        rw [sq_abs] at this
        linarith
      refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h5 ω) (hp ω)).trans ?_
      have h6 : ∑ ω, p ω*(1+κ*(g ω-E)+(κ*J)^2) = 1+(κ*J)^2 := by
        have h7 (ω : Ω) : p ω*(1+κ*(g ω-E)+(κ*J)^2) = (1-κ*E+(κ*J)^2)*p ω+κ*(p ω*g ω) := by ring
        simp only [h7,sum_add_distrib,← mul_sum,hs]
        rw [← hE]; ring
      rw [h6]
      linarith [add_one_le_exp ((κ*J)^2)]
    have h5 : ∑ ω, p ω*(exp (κ*(g ω-E))*exp (t*(κ*J)^2)) =
        (∑ ω, p ω*exp (κ*(g ω-E)))*exp (t*(κ*J)^2) := by
      rw [sum_mul]; exact sum_congr rfl fun ω _ => by ring
    rw [h5]
    refine (mul_le_mul_of_nonneg_right h4 (exp_pos _).le).trans_eq ?_
    rw [← exp_add]; congr 1; push_cast; ring

/-- Such a function rarely exceeds its mean by much. -/
theorem draws_tail (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) {J x : ℝ} {t : ℕ} (ht : 0 < t)
    (hJ : 0 < J) (hx : 0 ≤ x) (hx1 : x ≤ 2*t*J) (f : (ℕ → Ω) → ℝ)
    (hf : ∀ k < t, ∀ s s' : ℕ → Ω, (∀ i, i ≠ k → s i = s' i) → |f s-f s'| ≤ J) :
    draws p t (fun s => if f s ≤ draws p t f+x then 0 else 1) ≤ exp (-(x^2/(4*t*J^2))) := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  obtain ⟨κ,hκ⟩ : ∃ κ, κ = x/(2*t*J^2) := ⟨_,rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have h1 := draws_exp hp hs hκ0 (by rw [hκ,div_mul_eq_mul_div,div_le_one (by positivity)]; nlinarith) t f hf
  have h2 : draws p t (fun s => if f s ≤ draws p t f+x then 0 else 1) ≤
      draws p t fun s => exp (-(κ*x))*exp (κ*(f s-draws p t f)) := draws_mono hp t fun s => by
    split
    · positivity
    · rename_i h3
      rw [← exp_add]
      refine one_le_exp ?_
      have := mul_le_mul_of_nonneg_left (not_le.mp h3).le hκ0
      linarith
  rw [draws_scale] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans_eq ?_)
  rw [← exp_add]; congr 1
  rw [hκ]; field_simp; ring

#print axioms JointRanks.tally_square
#print axioms JointRanks.draws_tail
end JointRanks
