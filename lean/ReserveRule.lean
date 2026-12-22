import ReserveSpend

/-! The complete rule for given charges: updates of the reserve, then the payments. -/
noncomputable section
namespace JointRanks.Field.Rates
open Finset Real Curve
variable {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty Ω] {F : Field Ω A} {Q : F.Rates}

/-- Sizes for the updates of the reserve and the conditions on them. -/
structure Runs (Q : F.Rates) where
  η : ℝ
  ε : ℝ
  N₀ : ℕ
  hη : 0 < η
  hε : 0 < ε
  hε1 : ε ≤ 1
  hN₀ : 0 < N₀
  step : η*(2+F.k₁/(8*Q.δ)*F.Γ) ≤ 1
  slow : 2*(1/F.ς+1) ≤ ε*Q.β*(η*N₀)
  run₁ : 32 ≤ ε^2*Q.β*N₀
  run₂ : F.k₁^2*F.Γ/(32*Q.δ^2)/N₀ ≤ ε^2*Q.β
  total : (1/F.ς+1)*(2*F.U₀+F.k₁/(8*Q.δ)*F.U₁)/√N₀+
    η*(16+F.k₁^2*F.Γ/(32*Q.δ^2)*F.G₁+Fintype.card A*Q.β^2) ≤ ε*F.V₀

variable (R : Q.Runs)

/-- The reserve that the rule uses. -/
def Runs.vec (R : Q.Runs) (s : ℕ → Ω) : A → ℝ := F.reserve Q.δ R.η Q.β R.N₀ s

omit [Nonempty Ω] in
theorem vec_good (s : ℕ → Ω) : F.Good (R.vec s) := by
  have hN : (0:ℝ) < R.N₀ := Nat.cast_pos.mpr R.hN₀
  have hstep := fun x ω => move_good (F:=F) Q.hδ R.hη Q.hβ.le R.step x ω
  have h0 : ConvexOn ℝ {x : A → ℝ | ∀ i, 0 ≤ x i} (F.budget Q.β) := budget_convex
  refine ⟨(reserve_convex (F:=F) R.hN₀ s h0).1,fun c => ?_⟩
  have h1 := tally_le (step:=F.move Q.δ R.η Q.β) (h:=fun x _ => x c) (h':=fun _ _ => 1/F.ς+1)
    (Q:=F.Good) hstep (fun x _ hx => hx.2 c) R.N₀ (zero_good (F:=F)) s
  rw [tally_const] at h1
  unfold Runs.vec reserve
  rw [div_le_iff₀ hN]
  linarith

/-- The excess load on a name. -/
theorem vec_load (c : A) : draws F.p R.N₀ (fun s => max (F.load Q.δ (R.vec s) c-Q.β) 0) ≤
    R.ε*(Q.β+F.g c) := by
  have hβ := Q.hβ
  have hη := R.hη
  have hε := R.hε
  have hε1 := R.hε1
  have hN : (0:ℝ) < R.N₀ := Nat.cast_pos.mpr R.hN₀
  have hg := F.g_nonneg c
  refine (reserve_load (F:=F) Q.hδ hη hβ.le R.step R.hN₀ c).trans ?_
  have h1 : (1/F.ς+1)/(R.η*R.N₀) ≤ R.ε*Q.β/2 := by
    rw [div_le_iff₀ (by positivity)]; linarith [R.slow]
  have h2 : R.ε*Q.β ≤ Q.β := mul_le_of_le_one_left hβ.le hε1
  set X := F.k₁^2*F.Γ/(32*Q.δ^2)
  have h3 : √((4*(Q.β+(1/F.ς+1)/(R.η*R.N₀))+X*F.g c)/R.N₀) ≤ R.ε*(Q.β/2+F.g c) := by
    refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h4 : (4*(Q.β+(1/F.ς+1)/(R.η*R.N₀))+X*F.g c)/R.N₀ ≤ 8*Q.β/R.N₀+X/R.N₀*F.g c := by
      have e : 8*Q.β/R.N₀+X/R.N₀*F.g c = (8*Q.β+X*F.g c)/R.N₀ := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    have h5 : 8*Q.β/R.N₀ ≤ R.ε^2*(Q.β^2/4) := by
      rw [div_le_iff₀ hN]
      have := mul_le_mul_of_nonneg_right R.run₁ hβ.le
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right R.run₂ hg
    have h7 : 0 ≤ R.ε^2*F.g c^2 := by positivity
    calc _ ≤ R.ε^2*(Q.β^2/4)+R.ε^2*Q.β*F.g c := by linarith
      _ ≤ _ := by nlinarith
  have e : R.ε*(Q.β+F.g c) = R.ε*Q.β/2+R.ε*(Q.β/2+F.g c) := by ring
  rw [e]
  exact add_le_add h1 h3

theorem vec_spill : draws F.p R.N₀ (fun s => Q.spill (R.vec s)) ≤
    R.ε*(4*F.L₁*Q.β/Q.h+F.G₁) := by
  have hβ := Q.hβ
  have hh := Q.hh
  have hε := R.hε
  unfold spill
  rw [draws_sum _ F.p_sum]
  have h1 (c : A) : draws F.p R.N₀ (fun s => if Q.h ≤ 2*F.top c then
      max (F.load Q.δ (R.vec s) c-Q.β) 0 else 0) ≤ R.ε*(2*Q.β/Q.h)*F.top c+R.ε*F.g c := by
    have ht : 0 ≤ F.top c := (F.M_nonneg (x:=fun _ => 0) (fun _ => le_rfl) c).trans
      (F.M_top _ (fun _ => le_rfl) c)
    by_cases h : Q.h ≤ 2*F.top c
    · simp only [if_pos h]
      refine (vec_load R c).trans ?_
      have h2 : Q.β ≤ 2*Q.β/Q.h*F.top c := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hh]; nlinarith
      have := mul_le_mul_of_nonneg_left h2 hε.le
      linarith
    · simp only [if_neg h]
      rw [draws_const F.p_sum]
      have := F.g_nonneg c
      positivity
  refine (sum_le_sum fun c _ => h1 c).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h2 := mul_le_mul_of_nonneg_left F.top_sum (show 0 ≤ R.ε*(2*Q.β/Q.h) by positivity)
  have h3 := mul_le_mul_of_nonneg_left F.g_sum hε.le
  have e : R.ε*(4*F.L₁*Q.β/Q.h+F.G₁) = R.ε*(2*Q.β/Q.h)*(2*F.L₁)+R.ε*F.G₁ := by ring
  rw [e]; linarith

theorem vec_miss (hε : R.ε*(1+1/Q.χ) ≤ Q.κ) (c : A) :
    draws F.p R.N₀ (fun s => Q.miss (R.vec s) c) ≤ Q.κ*Q.β := by
  have hβ := Q.hβ
  have hκ := Q.hκ
  unfold miss
  by_cases h : F.g c ≤ Q.β/Q.χ
  · simp only [if_pos h]
    refine (vec_load R c).trans ?_
    have h1 := mul_le_mul_of_nonneg_left h R.hε.le
    have h2 := mul_le_mul_of_nonneg_right hε hβ.le
    have e : R.ε*(1+1/Q.χ)*Q.β = R.ε*Q.β+R.ε*(Q.β/Q.χ) := by ring
    linarith
  · simp only [if_neg h]
    rw [draws_const F.p_sum]; positivity

/-- What the complete rule earns. -/
theorem field_rule {l b y e : ℝ} {w : A → ℝ} {a : A} (hb : 0 < b) (hl0 : 0 < l)
    (hl : F.V₀/Q.β+Q.waste+b ≤ l)
    (hspill : R.ε*F.V₀/Q.β+4/Q.β*(R.ε*(4*F.L₁*Q.β/Q.h+F.G₁)) ≤ Q.κ*l) (hε : R.ε*(1+1/Q.χ) ≤ Q.κ)
    (htail : Q.most*exp (-(b^2/(8*Q.N*Q.jump^2))) ≤ Q.κ*Q.β) (hb1 : b ≤ 4*Q.N*Q.jump)
    (hς : F.ς*(1+Q.cap/(4*Q.δ*Q.β)) ≤ Q.κ) (hU : 0 < F.U₂) (hU1 : 0 ≤ F.U₁)
    (hw : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c ≤ 1) (he : 0 ≤ e) (hy0 : 0 ≤ y)
    (hc : ∀ x, F.Good x → ∀ z : A → ℝ, (∀ c, min 1 (x c) ≤ z c) →
      y ≤ (∑ c, z c*w c)+e+F.a x a+2*F.top a ∧
      (0 < z a → y ≤ (∑ c, z c*w c)+e+F.a x a+F.B x a/(4*z a)) ∧ (1 ≤ z a → y ≤ (∑ c, z c*w c)+e)) :
    y*(1-Q.κ) ≤ l*draws F.p R.N₀ (fun s => draws F.p (Q.N+Q.N) fun s' =>
      ∑ c, Q.share l (R.vec s) s' c*w c)+e+(1+10*Q.κ)*Q.β := by
  have hβ := Q.hβ
  have hκ := Q.hκ
  let D (s : ℕ → Ω) := draws F.p (Q.N+Q.N) fun s' => ∑ c, Q.share l (R.vec s) s' c*w c
  let ex (s : ℕ → Ω) := max (F.budget Q.β (R.vec s)-F.V₀) 0
  have h1 (s : ℕ → Ω) : y ≤ (e+(1+6*Q.κ)*Q.β)+((l*D s+4*Q.miss (R.vec s) a)+
      (y/(l*Q.β)*ex s+4*y/(l*Q.β)*Q.spill (R.vec s))) := by
    have hx := vec_good R s
    obtain ⟨c1,c2,c3⟩ := hc _ hx _ fun c => pay_min (Q:=Q) hx.1 c
    have h2 := pay_short hx.1 hς c1 c2 c3
    have hm : 0 ≤ Q.miss (R.vec s) a := by unfold miss; split; exacts [le_max_right _ _,le_rfl]
    have h3 := spend (Q:=Q) hl0 hb hx hw hw1 (r:=e+(1+5*Q.κ)*Q.β+4*Q.miss (R.vec s) a) (by positivity)
      (by linarith) hy0 hU hU1 hb1
    have h4 := pay_total (Q:=Q) hx.1
    have hsp : 0 ≤ Q.spill (R.vec s) := sum_nonneg fun c _ => by
      split; exacts [le_max_right _ _,le_rfl]
    have h5 : max ((∑ c, draws F.p Q.N fun s' => Q.middle (R.vec s) s' c)+b-l) 0 ≤
        1/Q.β*ex s+4/Q.β*Q.spill (R.vec s) := by
      have h6 : F.budget Q.β (R.vec s)/Q.β ≤ F.V₀/Q.β+1/Q.β*ex s := by
        have h7 : F.budget Q.β (R.vec s) ≤ F.V₀+ex s := by
          have := le_max_left (F.budget Q.β (R.vec s)-F.V₀) 0
          simp only [ex]; linarith
        have e1 : F.V₀/Q.β+1/Q.β*ex s = (F.V₀+ex s)/Q.β := by ring
        rw [e1]; gcongr
      have h7 : 0 ≤ ex s := le_max_right _ _
      exact max_le (by linarith) (by positivity)
    have h6 : y*(max ((∑ c, draws F.p Q.N fun s' => Q.middle (R.vec s) s' c)+b-l) 0/l) ≤
        y/(l*Q.β)*ex s+4*y/(l*Q.β)*Q.spill (R.vec s) := by
      have h7 : max ((∑ c, draws F.p Q.N fun s' => Q.middle (R.vec s) s' c)+b-l) 0/l ≤
          (1/Q.β*ex s+4/Q.β*Q.spill (R.vec s))/l := by gcongr
      refine (mul_le_mul_of_nonneg_left h7 hy0).trans_eq ?_
      field_simp
    have e1 := mul_sub y 1 (max ((∑ c, draws F.p Q.N fun s' => Q.middle (R.vec s) s' c)+b-l) 0/l)
    rw [mul_one] at e1
    rw [e1] at h3
    simp only [D]
    linarith
  have h2 := draws_mono F.p_nonneg R.N₀ h1
  rw [draws_const F.p_sum,draws_add F.p_sum,draws_plus,draws_plus,draws_plus,draws_scale,draws_scale,
    draws_scale,draws_scale] at h2
  have h3 := vec_miss R hε a
  have h4 := vec_spill R
  have h5 : draws F.p R.N₀ ex ≤ R.ε*F.V₀ :=
    (reserve_budget (F:=F) Q.hδ R.hη hβ.le R.step R.hN₀).trans R.total
  have h6 : y/(l*Q.β)*draws F.p R.N₀ ex ≤ y/(l*Q.β)*(R.ε*F.V₀) := by gcongr
  have h7 : 4*y/(l*Q.β)*draws F.p R.N₀ (fun s => Q.spill (R.vec s)) ≤
      4*y/(l*Q.β)*(R.ε*(4*F.L₁*Q.β/Q.h+F.G₁)) := by gcongr
  have h8 : y/(l*Q.β)*(R.ε*F.V₀)+4*y/(l*Q.β)*(R.ε*(4*F.L₁*Q.β/Q.h+F.G₁)) ≤ y*Q.κ := by
    have e1 : y/(l*Q.β)*(R.ε*F.V₀)+4*y/(l*Q.β)*(R.ε*(4*F.L₁*Q.β/Q.h+F.G₁)) =
        y*((R.ε*F.V₀/Q.β+4/Q.β*(R.ε*(4*F.L₁*Q.β/Q.h+F.G₁)))/l) := by field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_left (by rw [div_le_iff₀ hl0]; exact hspill) hy0
  linarith

#print axioms JointRanks.Field.Rates.field_rule
end JointRanks.Field.Rates
