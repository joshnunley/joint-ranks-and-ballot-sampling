import HideWeight

/-! Flags from two measures on the unit interval. The positions of the block are flagged
independently with a random chance x. The measure a is the law of x, and the measure c
replaces x a(dx) for the position that holds the favored name. -/
noncomputable section
namespace JointRanks.Hide
open Finset JointRanks.Rare
variable {ι : Type} [Fintype ι] {x a c : ι → ℝ} {b d : ℕ} {K : ℝ}

/-- Chance of j given flags and k given gaps under the measure w. -/
def mom (w x : ι → ℝ) (j k : ℕ) : ℝ := ∑ i, w i*(x i^j*(1-x i)^k)

theorem mom_split (w x : ι → ℝ) (j k : ℕ) : mom w x (j+1) k + mom w x j (k+1) = mom w x j k := by
  unfold mom
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem mom_nonneg (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) (hw : ∀ i, 0 ≤ a i) (j k : ℕ) :
    0 ≤ mom a x j k := sum_nonneg fun i _ => mul_nonneg (hw i)
      (mul_nonneg (pow_nonneg (h0 i) _) (pow_nonneg (by linarith [h1 i]) _))

/-- Two measures that serve the elections. -/
structure Pair (x a c : ι → ℝ) : Prop where
  low : ∀ i, 0 ≤ x i
  high : ∀ i, x i ≤ 1
  law : ∀ i, 0 ≤ a i
  alt : ∀ i, 0 ≤ c i
  total : ∑ i, a i = 1
  some : 0 < ∑ i, c i
  most : ∑ i, c i ≤ 1

/-- Flags seen when one position of the block is drawn from c. -/
def extra (b : ℕ) (c x : ι → ℝ) (j k : ℕ) : ℝ :=
  j*mom c x (j-1) k + ((b:ℝ)-j-k)*mom c x j k

theorem extra_split (b : ℕ) (c x : ι → ℝ) (j k : ℕ) :
    extra b c x (j+1) k + extra b c x j (k+1) = extra b c x j k := by
  unfold extra
  rcases j with _ | j
  · have h := mom_split c x 0 k
    simp only [Nat.zero_add,Nat.sub_self,Nat.zero_sub] at h ⊢
    push_cast
    linear_combination ((b:ℝ)-k-1)*h
  · have h1 := mom_split c x j k
    have h2 := mom_split c x (j+1) k
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination ((b:ℝ)-j-k-2)*h2 + ((j:ℝ)+1)*h1

def flagged (b : ℕ) (K : ℝ) (x a c : ι → ℝ) (j k : ℕ) : ℝ :=
  (1-b/K)*mom a x j k + extra b c x j k/(K*∑ i, c i)

def favored (b : ℕ) (K : ℝ) (x c : ι → ℝ) (j k : ℕ) : ℝ :=
  ((1-b/K)*mom c x j k + extra b c x (j+1) k/(K*∑ i, c i))/K

theorem extra_low (h : Pair x a c) {j k : ℕ} (hj : j+k ≤ b) : 0 ≤ extra b c x j k := by
  have h1 : (0:ℝ) ≤ (b:ℝ)-j-k := by
    have : (j:ℝ)+k ≤ b := by exact_mod_cast hj
    linarith
  exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (mom_nonneg h.low h.high h.alt _ _))
    (mul_nonneg h1 (mom_nonneg h.low h.high h.alt _ _))

theorem pair_flags (h : Pair x a c) (hb : 0 < b) (hK : (b:ℝ) < K) :
    Flags b (flagged b K x a c) (favored b K x c) := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hK0 : 0 < K := hb'.trans hK
  have hn := h.some
  have hq : 0 ≤ 1-(b:ℝ)/K := by
    have : (b:ℝ)/K < 1 := (div_lt_one hK0).mpr hK
    linarith
  have ha := mom_nonneg h.low h.high h.law
  have hc := mom_nonneg h.low h.high h.alt
  have hKn : 0 < K*∑ i, c i := mul_pos hK0 hn
  refine ⟨?_,fun j k _ => ?_,fun j k _ => ?_,fun k hk => ?_,fun j k hj => ?_,fun j k hj => ?_⟩
  · have h1 : mom a x 0 0 = 1 := by unfold mom; simpa using h.total
    have h2 : extra b c x 0 0 = b*∑ i, c i := by unfold extra mom; simp
    unfold flagged
    rw [h1,h2]
    field_simp
    ring
  · unfold flagged
    rw [← mom_split a x j k,← extra_split b c x j k]; ring
  · unfold favored
    rw [← mom_split c x j k,← extra_split b c x (j+1) k]; ring
  · exact add_nonneg (mul_nonneg hq (ha _ _)) (div_nonneg (extra_low h (by omega)) hKn.le)
  · exact div_nonneg (add_nonneg (mul_nonneg hq (hc _ _))
      (div_nonneg (extra_low h (by omega)) hKn.le)) hK0.le
  · unfold flagged favored
    set E := extra b c x (j+1) k
    have hE : ((j:ℝ)+1)*mom c x j k ≤ E := by
      have h1 : (0:ℝ) ≤ (b:ℝ)-(j+1:ℕ)-k := by
        have : ((j+1:ℕ):ℝ)+k ≤ b := by exact_mod_cast (by omega : j+1+k ≤ b)
        linarith
      have h2 := mul_nonneg h1 (hc (j+1) k)
      unfold E extra
      rw [Nat.add_sub_cancel]
      push_cast at h2 ⊢
      linarith
    have hE0 : 0 ≤ E := extra_low h (by omega)
    have hj1 : (j:ℝ)+1 ≤ b := by exact_mod_cast (by omega : j+1 ≤ b)
    have hnE : E ≤ E/∑ i, c i := by
      rw [le_div_iff₀ hn]; exact mul_le_of_le_one_right hE0 h.most
    have e1 : ((j:ℝ)+1)*(((1-b/K)*mom c x j k+E/(K*∑ i, c i))/K) =
        ((1-b/K)*(((j:ℝ)+1)*mom c x j k)+((j:ℝ)+1)/K*(E/∑ i, c i))/K := by
      field_simp
    have e2 : E/(K*∑ i, c i) = E/(∑ i, c i)/K := by field_simp
    rw [e1,e2]
    have h3 : ((j:ℝ)+1)/K ≤ b/K := div_le_div_of_nonneg_right hj1 hK0.le
    have h4 : 0 ≤ E/∑ i, c i := div_nonneg hE0 hn.le
    have h5 : ((1-b/K)*(((j:ℝ)+1)*mom c x j k)+((j:ℝ)+1)/K*(E/∑ i, c i)) ≤ E/∑ i, c i := by
      have h6 := mul_le_mul_of_nonneg_left (hE.trans hnE) hq
      have h7 := mul_le_mul_of_nonneg_right h3 h4
      linarith
    have h8 := div_le_div_of_nonneg_right h5 hK0.le
    have h9 := mul_nonneg hq (ha (j+1) k)
    linarith

/-- The measures agree up to a small one-sided error on the flags of d positions. -/
def Close (ε : ℝ) (x a c : ι → ℝ) (j k : ℕ) : Prop :=
  mom c x j k ≤ mom a x (j+1) k ∧
    ((j:ℝ)+1)*(mom a x (j+1) k-mom c x j k) ≤ ε*mom a x (j+1) k

theorem close_all {ε : ℝ} (h : ∀ j k, j+k+1 = d → Close ε x a c j k) (n : ℕ) :
    ∀ j k, j+k+1+n = d → Close ε x a c j k := by
  induction n with
  | zero => exact fun j k hj => h j k (by omega)
  | succ n ih =>
    intro j k hj
    obtain ⟨h1,h2⟩ := ih (j+1) k (by omega)
    obtain ⟨h3,h4⟩ := ih j (k+1) (by omega)
    unfold Close
    rw [← mom_split a x (j+1) k,← mom_split c x j k]
    push_cast at h2
    constructor
    · linarith
    · nlinarith

theorem favored_near (h : Pair x a c) (hb : 0 < b) (hK : (b:ℝ) < K) {ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ j k, j+k+1 = d → Close ε x a c j k) {j k : ℕ} (hj : j+k+1 ≤ d) (hdb : d ≤ b) :
    K*favored b K x c j k ≤ flagged b K x a c (j+1) k ∧
      ((j:ℝ)+1)*(flagged b K x a c (j+1) k - K*favored b K x c j k) ≤
        ε*flagged b K x a c (j+1) k := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hK0 : 0 < K := hb'.trans hK
  have hn := h.some
  have hq : 0 ≤ 1-(b:ℝ)/K := by
    have : (b:ℝ)/K < 1 := (div_lt_one hK0).mpr hK
    linarith
  obtain ⟨h1,h2⟩ := close_all hc (d-(j+k+1)) j k (by omega)
  have e1 : K*favored b K x c j k = (1-b/K)*mom c x j k + extra b c x (j+1) k/(K*∑ i, c i) := by
    unfold favored; field_simp
  have hE : 0 ≤ extra b c x (j+1) k/(K*∑ i, c i) :=
    div_nonneg (extra_low h (by omega)) (mul_pos hK0 hn).le
  rw [e1]
  unfold flagged
  have h3 := mul_le_mul_of_nonneg_left h1 hq
  have h4 := mul_le_mul_of_nonneg_left h2 hq
  have h5 := mul_nonneg hε hE
  constructor
  · linarith
  · linarith

theorem favored_same (hK : 0 < K)
    (hc : ∀ j k, j+k+1 = d → mom c x j k = mom a x (j+1) k) {j k : ℕ} (hj : j+k+1 ≤ d) :
    K*favored b K x c j k = flagged b K x a c (j+1) k := by
  have h1 : ∀ n j k, j+k+1+n = d → mom c x j k = mom a x (j+1) k := by
    intro n
    induction n with
    | zero => exact fun j k hj => hc j k (by omega)
    | succ n ih =>
      intro j k hj
      rw [← mom_split a x (j+1) k,← mom_split c x j k,ih (j+1) k (by omega),ih j (k+1) (by omega)]
  unfold favored flagged
  rw [h1 (d-(j+k+1)) j k (by omega)]
  field_simp

/-- Chance that the favored name stands alone at a given place. -/
theorem favored_alone (hb : 0 < b) (_hK : 0 < K) :
    favored b K x c 0 (b-1) = mom c x 0 (b-1)*((1-b/K)+1/(K*∑ i, c i))/K := by
  have h1 : extra b c x (0+1) (b-1) = mom c x 0 (b-1) := by
    unfold extra
    rw [Nat.cast_sub hb]
    simp
  unfold favored
  rw [h1]; ring

#print axioms JointRanks.Hide.pair_flags
#print axioms JointRanks.Hide.favored_near
#print axioms JointRanks.Hide.favored_same
end JointRanks.Hide
