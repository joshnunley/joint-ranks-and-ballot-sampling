import DegreeChoice
import Trial

/-! Finite ballot mixtures are averaged before rounding. The bound
after normalization has exactly one rounding term per round. -/
noncomputable section
namespace JointRanks
open Finset
variable {A Ω : Type} [Fintype A] [Fintype Ω]
    {p : Ω → ℝ} {f : Ω → A → ℝ} {l m e C : ℝ}

def avg (p : Ω → ℝ) (f : Ω → A → ℝ) (i : A) := ∑ ω, p ω * f ω i
def rounded (m x : ℝ) := (⌈m*x⌉₊:ℝ)/m

theorem rounded_bounds (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ rounded m x ∧ rounded m x ≤ x+1/m ∧ rounded m x ≤ 2 := by
  have h : 0 < m := by linarith
  have hu : rounded m x ≤ x+1/m := by
    rw [rounded,div_le_iff₀ h,add_mul,div_mul_cancel₀ _ h.ne',mul_comm x]
    exact (Nat.ceil_lt_add_one (mul_nonneg h.le hx)).le
  exact ⟨(le_div_iff₀' h).mpr (Nat.le_ceil _),hu,hu.trans
    (by linarith only [hx',one_div_le_one_div_of_le zero_lt_one hm])⟩

theorem avg_exchange (p : Ω → ℝ) (f : Ω → A → ℝ) (y : A → ℝ) :
    (∑ i, y i * avg p f i) = ∑ ω, p ω * ∑ i, y i * f ω i := by
  simp only [avg,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun ω _ => sum_congr rfl fun i _ => by ring

omit [Fintype A] in
theorem avg_rounded (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) (hm : 1 ≤ m)
    (hf : ∀ ω i, 0 ≤ f ω i ∧ f ω i ≤ 1) (i : A) :
    0 ≤ avg p f i ∧ avg p f i ≤ rounded m (avg p f i) ∧
      rounded m (avg p f i) ≤ avg p f i + 1/m ∧ rounded m (avg p f i) ≤ 2 := by
  have h : 0 ≤ avg p f i := sum_nonneg fun ω _ => mul_nonneg (hp ω) (hf ω i).1
  have h1 : avg p f i ≤ 1 := (sum_le_sum (s:=univ) fun ω _ =>
    mul_le_of_le_one_right (hp ω) (hf ω i).2).trans_eq hs
  exact ⟨h,rounded_bounds hm h h1⟩

theorem round_price (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) (hm : 1 ≤ m)
    (hf : ∀ ω i, 0 ≤ f ω i ∧ f ω i ≤ 1) (hl : 0 < l)
    {q : A → ℝ} (hq : ∀ i, 0 ≤ q i) (h1 : ∑ i, q i = 1)
    (hc : ∀ ω, ∑ i, l*q i * f ω i ≤ C) :
    (∑ i, q i * rounded m (avg p f i)) ≤ C/l + 1/m := by
  have hi := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (avg_rounded hp hs hm hf i).2.2.1 (hq i))
  simp only [mul_add,sum_add_distrib,← sum_mul,h1,one_mul] at hi
  refine hi.trans (add_le_add_left ((le_div_iff₀' hl).mpr ?_) _)
  have hu := sum_le_sum (s:=univ) fun ω _ => mul_le_mul_of_nonneg_left (hc ω) (hp ω)
  rw [← sum_mul,hs,one_mul,← avg_exchange] at hu
  rw [mul_sum]
  simpa only [mul_assoc] using hu

theorem round_welfare (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) (hm : 1 ≤ m)
    (hf : ∀ ω i, 0 ≤ f ω i ∧ f ω i ≤ 1)
    (u : Ω → A → ℝ) (y : A → ℝ) (a : A)
    (hu : ∀ ω, u ω a - ∑ i, y i * u ω i ≤ f ω a + e) :
    avg p u a - ∑ i, y i * avg p u i ≤ rounded m (avg p f a) + e := by
  rw [avg_exchange]
  apply le_trans _ (add_le_add_left (avg_rounded hp hs hm hf a).2.1 _)
  have h := sum_le_sum (s:=univ) fun ω _ => mul_le_mul_of_nonneg_left (hu ω) (hp ω)
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,hs,one_mul] at h
  exact h

#print axioms rounded_bounds
#print axioms avg_exchange
#print axioms avg_rounded
#print axioms round_price
#print axioms round_welfare
end JointRanks
