import TemplateUpper
import ListStrict

/-! One electorate whose ballots are fully known. Its cost is the best factor that one lottery
achieves against all utilities that agree with the ballots. A cost close to 2√(Cm) gives
amounts on the ballots whose mean return is close to the largest possible one. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real JointRanks.Reading JointRanks.Rankings JointRanks.Stationary
variable {m n : ℕ}

/-- The factors of the lotteries that know all ballots. -/
def soloFactors (R : Fin n → Ballot m) : Set ℝ := {F | 0 ≤ F ∧ ∃ q : Fin m → ℝ, Reading.lottery q ∧
  ∀ u : Fin n → Fin m → ℝ, (∀ v, agrees (R v) (u v)) →
    ∀ a, welfare u a ≤ F*∑ c, q c*welfare u c}

/-- The least worst ratio for this electorate. -/
def solo (R : Fin n → Ballot m) : ℝ := sInf (soloFactors R)

theorem solo_below (R : Fin n → Ballot m) : BddBelow (soloFactors R) := ⟨0,fun _ h => h.1⟩

/-- Weighted utilities on one electorate are amounts that respect all limits. -/
theorem charged_fits [NeZero m] (hn : 0 < n) {R : Fin n → Ballot m} {z : Unit → Fin m → ℝ}
    {w : Unit → Fin m → Fin n → Fin m → ℝ} (hw : Charges (fun _ => R) z w)
    (hc : ∀ c, column w c ≤ 1) :
    ∃ s, Fits (m/(n:ℝ)^2) R (z ()) s ∧ ∑ v, Rankings.gain (s v) = own w := by
  classical
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hw0 (b v c) : 0 ≤ w () b v c := (hw () b v).low c
  have hcol (c) : column w c = ∑ b, ∑ v, w () b v c := Fintype.sum_unique _
  have hown : own w = ∑ b, ∑ v, w () b v b := Fintype.sum_unique _
  let s (v : Fin n) (i : Fin m) : ℝ := ((i.val:ℝ)+1)*w () (R v i) v (R v i)
  have hs (v i) : s v i/((i.val:ℝ)+1) = w () (R v i) v (R v i) :=
    mul_div_cancel_left₀ _ (by positivity)
  refine ⟨s,⟨fun v i => mul_nonneg (by positivity) (hw0 _ _ _),
    fun v i => scaled_own (hw () (R v i) v) i,fun a => (hw () a ⟨0,hn⟩).nonneg,fun a => ?_,?_⟩,?_⟩
  · refine le_trans ?_ (hc a)
    rw [hcol,sum_comm]
    refine sum_le_sum fun v _ => ?_
    unfold later
    simp only [hs]
    rw [← Equiv.sum_comp (R v) fun b => w () b v a]
    refine sum_le_sum fun i _ => ?_
    split
    · rename_i hi
      have h2 := (hw () (R v i) v).anti _ _ hi
      rwa [Equiv.apply_symm_apply] at h2
    · exact hw0 _ _ _
  · have h1 : (n:ℝ)*∑ a, z () a = ∑ c, column w c := by
      simp only [hcol]
      rw [sum_comm,mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      have h2 (v) : ∑ c, w () a v c = z () a := (hw () a v).sum
      simp only [h2]
      simp
    have h2 : ∑ c, column w c ≤ m := (sum_le_sum fun c _ => hc c).trans (by simp)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith
  · rw [hown,sum_comm]
    unfold Rankings.gain
    refine sum_congr rfl fun v _ => ?_
    simp only [hs]
    exact Equiv.sum_comp (R v) fun b => w () b v b

/-- A factor below the cost is beaten by some amounts. -/
theorem solo_fits (hn : 0 < n) (hm : 0 < m) {R : Fin n → Ballot m} {F : ℝ} (hF : 0 ≤ F)
    (h : F < solo R) : ∃ z s, Fits (m/(n:ℝ)^2) R z s ∧ F < ∑ v, Rankings.gain (s v) := by
  have : NeZero m := ⟨hm.ne'⟩
  by_contra hc
  push Not at hc
  refine absurd (csInf_le (solo_below R) ?_) (not_le.mpr h)
  obtain ⟨q,hq,h1⟩ := rule_exists (Θ:=Unit) (P:=fun _ => R) hm hF fun z w hw hw1 => by
    obtain ⟨s,hs,h2⟩ := charged_fits hn hw hw1
    rw [← h2]
    exact hc _ s hs
  refine ⟨hF,q,hq,fun u hu a => ?_⟩
  have h2 := h1 () u hu a
  simp only [welfare,mul_div_assoc']
  rw [← sum_div,mul_div_assoc']
  exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg n)

/-- The scale n√(C/m), and what it balances. -/
theorem solo_scale (hn : 0 < n) (hm : 0 < m) : 0 < n*√(V 0/m) ∧
    n*(n*√(V 0/m)*(m/(n:ℝ)^2)+V 0/(n*√(V 0/m))) = 2*√(V 0*m) ∧
      n*√(V 0/m)*√(V 0*m) = n*V 0 ∧ n*√(V 0/m)*(m/(n:ℝ)^2*n) = n*V 0/(n*√(V 0/m)) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hC := value_pos
  have h1 : 0 < √(V 0/m) := sqrt_pos.mpr (by positivity)
  have h2 : √(V 0/m)*√(V 0/m) = V 0/m := mul_self_sqrt (by positivity)
  have h3 : √(V 0*m) = √(V 0/m)*m := by
    rw [show V 0*m = V 0/m*(m:ℝ)^2 by field_simp,sqrt_mul (by positivity),sqrt_sq hm'.le]
  have h4 : V 0 = √(V 0/m)*√(V 0/m)*m := by rw [h2]; field_simp
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [h3]
    generalize √(V 0/m) = w at h1 h4 ⊢
    rw [h4]; field_simp; ring
  · rw [h3]
    generalize √(V 0/m) = w at h1 h4 ⊢
    rw [h4]; ring
  · generalize √(V 0/m) = w at h1 h4 ⊢
    rw [h4]; field_simp

#print axioms JointRanks.Templates.solo_fits
#print axioms JointRanks.Templates.solo_scale
end JointRanks.Templates
