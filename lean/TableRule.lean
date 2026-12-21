import ChooseTrial

/-! The concrete choices in Section 3. Ties among trial prices are
resolved in favor of the smallest mass. -/
noncomputable section
namespace JointRanks
open Finset Real

def bits (m : ℕ) := ⌈log (2*(m:ℝ)) / log 2⌉₊

def initial (m d : ℕ) := if d^4 ≤ bits m then 0 else ⌊√(d:ℝ)⌋₊ - 1

def cutoff (m : ℕ) := min m (⌈√(m:ℝ)⌉₊ * bits m)

theorem schedule {m d : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    initial m d < d ∧ initial m d < cutoff m ∧ cutoff m ≤ m := by
  have h : 0 < m := hd.trans_le hm
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast h
  have h2 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hb : 0 < bits m :=
    Nat.ceil_pos.mpr (div_pos (log_pos (by linarith)) (log_pos (by norm_num)))
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr (by positivity)
  have hc : 0 < ⌈√(m:ℝ)⌉₊ := Nat.ceil_pos.mpr hs
  have he : ⌊√(d:ℝ)⌋₊ ≤ d := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact (Nat.floor_le (sqrt_nonneg _)).trans
      (by nlinarith [sq_sqrt (by positivity : 0 ≤ (d:ℝ))])
  have he' : ⌊√(d:ℝ)⌋₊ ≤ ⌈√(m:ℝ)⌉₊ := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact (Nat.floor_le (sqrt_nonneg _)).trans
      ((sqrt_le_sqrt (Nat.cast_le.mpr hm)).trans (Nat.le_ceil _))
  have ha : ⌈√(m:ℝ)⌉₊ ≤ ⌈√(m:ℝ)⌉₊ * bits m := Nat.le_mul_of_pos_right _ hb
  refine ⟨?_,lt_min ?_ ?_,min_le_left _ _⟩ <;> unfold initial <;> split <;> omega

variable {m : ℕ} [NeZero m] {Ω : Type} [Fintype Ω]
    (b : Ω → Equiv.Perm (Fin m)) (p : Ω → ℝ) (d : ℕ)

def tableRule :=
  decision b p (d-initial m d) (initial m d) (cutoff m-initial m d) (m^3)

theorem table_invariance (hd : 0 < d) (hm : d ≤ m) {q : Ω → ℝ}
    (h : exactTables b p q d) : tableRule b p d = tableRule b q d := by
  have he := (schedule hd hm).1
  exact decision_visible b p _ _ _ _ (by omega) (by omega) hm h

theorem table_guarantee (hd : 0 < d) (hm : d ≤ m)
    (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) :
    let w := tableRule b p d
    let r := initial m d
    (∀ i, 0 ≤ w.2 i) ∧ (∑ i, w.2 i) = 1 ∧
    (∀ j : Fin m, w.1 ≤ finiteBound m (d-r) r (cutoff m-r) (m^3) (mass j)) ∧
    ∀ u : Ω → Fin m → ℝ, (∀ ω, agrees (b ω) (u ω)) →
      ∀ a, avg p u a ≤ w.1 * ∑ i, w.2 i * avg p u i := by
  obtain ⟨h1,h2,h3⟩ := schedule hd hm
  have h : 0 < m := hd.trans_le hm
  exact chosen_trial b p _ _ _ _ hp hs (by positivity) (by omega) (by omega) (by omega)

#print axioms schedule
#print axioms table_invariance
#print axioms table_guarantee
end JointRanks
