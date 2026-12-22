import KernelCoeff
import KernelBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! Counting independent probes that hit a set, and sums over the numbers of
earlier members of a set along a ballot. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real

theorem chance_zero (n : ℕ) (x : ℝ) : chance n x 0 = (1-x)^n := by simp [chance]

theorem chance_over {n i : ℕ} (h : n < i) (x : ℝ) : chance n x i = 0 := by
  simp [chance,Nat.choose_eq_zero_of_lt h]

theorem chance_succ (n i : ℕ) (x : ℝ) :
    chance (n+1) x (i+1) = x*chance n x i + (1-x)*chance n x (i+1) := by
  unfold chance
  rw [Nat.choose_succ_succ,Nat.add_sub_add_right,pow_succ]
  rcases Nat.lt_or_ge i n with h | h
  · rw [show n-i = n-(i+1)+1 by omega,pow_succ]
    push_cast; ring
  · rw [Nat.choose_eq_zero_of_lt (show n < i+1 by omega)]
    push_cast; ring

theorem chance_mean (n : ℕ) (x : ℝ) (g : ℕ → ℝ) :
    ∑ i ∈ range (n+2), chance (n+1) x i * g i =
      x*(∑ i ∈ range (n+1), chance n x i * g (i+1)) +
        (1-x)*(∑ i ∈ range (n+1), chance n x i * g i) := by
  have h1 : ∑ i ∈ range (n+1), chance n x i * g i =
      (∑ i ∈ range (n+1), chance n x (i+1) * g (i+1)) + chance n x 0 * g 0 := by
    rw [← sum_range_succ' (fun i => chance n x i * g i) (n+1),sum_range_succ _ (n+1),
      chance_over (Nat.lt_succ_self n),zero_mul,add_zero]
  rw [sum_range_succ' _ (n+1),h1]
  have h2 : chance (n+1) x 0 = (1-x)*chance n x 0 := by rw [chance_zero,chance_zero,pow_succ']
  rw [h2,mul_add,← mul_assoc,← add_assoc,mul_sum,mul_sum,← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [chance_succ]; ring

/-- Number of the probes f that fall in G. -/
def hits {α : Type} {n : ℕ} (G : α → Prop) [DecidablePred G] (f : Fin n → α) : ℕ :=
  (univ.filter fun s => G (f s)).card

theorem hits_cons {α : Type} {n : ℕ} (G : α → Prop) [DecidablePred G] (a : α) (f : Fin n → α) :
    hits G (Fin.cons a f : Fin (n+1) → α) = hits G f + if G a then 1 else 0 := by
  unfold hits
  simp only [card_filter,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  ring

theorem hits_le {α : Type} {n : ℕ} (G : α → Prop) [DecidablePred G] (f : Fin n → α) :
    hits G f ≤ n := (card_filter_le _ _).trans (by simp)

/-- Independent uniform probes give a binomial count. -/
theorem probe_mean {α : Type} [Fintype α] [Nonempty α] (G : α → Prop) [DecidablePred G] (n : ℕ)
    (g : ℕ → ℝ) : ∑ f : Fin n → α, 1/(Fintype.card α:ℝ)^n * g (hits G f) =
      ∑ i ∈ range (n+1), chance n ((univ.filter G).card/(Fintype.card α:ℝ)) i * g i := by
  have hc : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  set x := ((univ.filter G).card:ℝ)/(Fintype.card α:ℝ) with hx
  induction n generalizing g with
  | zero => simp [hits,chance]
  | succ n ih =>
    rw [chance_mean,← ih,← ih,← (Fin.consEquiv fun _ : Fin (n+1) => α).sum_comp,Fintype.sum_prod_type]
    have h1 (a : α) : ∑ f : Fin n → α, 1/(Fintype.card α:ℝ)^(n+1) *
        g (hits G ((Fin.consEquiv fun _ : Fin (n+1) => α) (a,f))) =
        if G a then 1/(Fintype.card α:ℝ)*(∑ f : Fin n → α, 1/(Fintype.card α:ℝ)^n * g (hits G f+1))
        else 1/(Fintype.card α:ℝ)*(∑ f : Fin n → α, 1/(Fintype.card α:ℝ)^n * g (hits G f)) := by
      have h2 (f : Fin n → α) : hits G ((Fin.consEquiv fun _ : Fin (n+1) => α) (a,f)) =
          hits G f + if G a then 1 else 0 := hits_cons G a f
      simp only [h2]
      split <;> rw [mul_sum] <;> refine sum_congr rfl fun f _ => ?_
      · rw [pow_succ]; field_simp
      · rw [pow_succ,add_zero]; field_simp
    simp only [h1]
    rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have h3 : ((univ.filter fun a => ¬G a).card:ℝ) = Fintype.card α - (univ.filter G).card := by
      have := card_filter_add_card_filter_not (s:=(univ : Finset α)) (p:=G)
      rw [card_univ] at this
      rw [← this]; push_cast; ring
    rw [h3,hx]
    field_simp

/-- The reciprocal square of a binomial count. -/
theorem reciprocal_square (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (∑ i ∈ range (n+1), chance n x i * (1/((i:ℝ)+1)^2)) * (((n:ℝ)+1)*(n+2)*x^2) ≤ 2 := by
  have h2 : 0 ≤ 1-x := by linarith
  have h3 (i : ℕ) (hi : i ∈ range (n+1)) : chance n x i * (1/((i:ℝ)+1)^2) * (((n:ℝ)+1)*(n+2)*x^2) ≤
      2*chance (n+2) x (i+2) := by
    have e1 : ((n:ℝ)+1)*(n+2)*n.choose i = (n+2).choose (i+2)*(i+1)*(i+2) := by
      have a1 := Nat.add_one_mul_choose_eq (n+1) (i+1)
      have a2 := Nat.add_one_mul_choose_eq n i
      have a1 := congrArg (Nat.cast : ℕ → ℝ) a1
      have a2 := congrArg (Nat.cast : ℕ → ℝ) a2
      push_cast at a1 a2
      linear_combination ((n:ℝ)+2)*a2 + ((i:ℝ)+1)*a1
    have e2 : n+2-(i+2) = n-i := by omega
    have e3 : chance n x i * (((n:ℝ)+1)*(n+2)*x^2) = chance (n+2) x (i+2)*((i+1)*(i+2)) := by
      unfold chance
      rw [e2,pow_add]
      linear_combination (x^i*(1-x)^(n-i)*x^2)*e1
    have e4 : ((i:ℝ)+1)*(i+2)*(1/((i:ℝ)+1)^2) ≤ 2 := by
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) i]
    have h4 := chance_nonneg (N:=n+2) h0 h1 (i+2)
    calc _ = chance n x i * (((n:ℝ)+1)*(n+2)*x^2) * (1/((i:ℝ)+1)^2) := by ring
      _ = chance (n+2) x (i+2)*(((i:ℝ)+1)*(i+2)*(1/((i:ℝ)+1)^2)) := by rw [e3]; ring
      _ ≤ chance (n+2) x (i+2)*2 := mul_le_mul_of_nonneg_left e4 h4
      _ = _ := mul_comm _ _
  rw [sum_mul]
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum]
  have h5 : ∑ i ∈ range (n+1), chance (n+2) x (i+2) ≤ 1 := by
    rw [← chance_sum (n+2) x,sum_range_succ' _ (n+2),sum_range_succ' _ (n+1)]
    have := chance_nonneg (N:=n+2) h0 h1 0
    have := chance_nonneg (N:=n+2) h0 h1 (0+1)
    linarith
  linarith

theorem reciprocal_one (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∑ i ∈ range (n+1), chance n x i * (1/((i:ℝ)+1)^2) ≤ 1 := by
  refine (sum_le_sum fun i _ => mul_le_of_le_one_right (chance_nonneg h0 h1 i) ?_).trans_eq
    (chance_sum n x)
  rw [div_le_one (by positivity)]
  nlinarith [Nat.cast_nonneg (α:=ℝ) i]

/-- Number of earlier positions in s. -/
def count (s : ℕ → Prop) [DecidablePred s] (j : ℕ) : ℕ := ((range j).filter s).card

theorem count_succ (s : ℕ → Prop) [DecidablePred s] (j : ℕ) :
    count s (j+1) = count s j + if s j then 1 else 0 := by
  unfold count
  rw [range_add_one,filter_insert]
  split
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem count_le (s : ℕ → Prop) [DecidablePred s] (j : ℕ) : count s j ≤ j :=
  (card_filter_le _ _).trans (by simp)

/-- The numbers of earlier members at the members are 0, 1, 2, and so on. -/
theorem count_sum (s : ℕ → Prop) [DecidablePred s] (g : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ range N, (if s j then g (count s j) else 0) = ∑ c ∈ range (count s N), g c := by
  induction N with
  | zero => simp [count]
  | succ N ih =>
    rw [sum_range_succ,ih,count_succ]
    split
    · rw [sum_range_succ]
    · simp

theorem square_tail {β : ℝ} (hβ : 0 < β) {g : ℕ → ℝ} (h0 : ∀ c, g c ≤ 1)
    (h1 : ∀ c : ℕ, g c * (c:ℝ)^2 ≤ 2*β^2) (N : ℕ) : ∑ c ∈ range N, g c ≤ 1+8*β := by
  have h2 (c : ℕ) : g (c+1) ≤ 16*β^2*(1/(2*β+c)-1/(2*β+(c+1:ℕ))) := by
    have hc := Nat.cast_nonneg (α:=ℝ) c
    have p1 : 0 < 2*β+c := by positivity
    have p2 : 0 < 2*β+(c+1:ℕ) := by positivity
    have e : 1/(2*β+c)-1/(2*β+(c+1:ℕ)) = 1/((2*β+c)*(2*β+(c+1:ℕ))) := by
      rw [div_sub_div _ _ p1.ne' p2.ne']; push_cast; ring
    rw [e,mul_one_div,le_div_iff₀ (by positivity)]
    have h3 := h0 (c+1)
    have h4 := h1 (c+1)
    have h5 : g (c+1)*(2*β+(c+1:ℕ))^2 ≤ 16*β^2 := by
      have : (2*β+((c+1:ℕ):ℝ))^2 ≤ 2*(2*β)^2+2*((c+1:ℕ):ℝ)^2 := by
        nlinarith [sq_nonneg (2*β-((c+1:ℕ):ℝ))]
      rcases le_total 0 (g (c+1)) with h | h
      · calc _ ≤ g (c+1)*(2*(2*β)^2+2*((c+1:ℕ):ℝ)^2) := mul_le_mul_of_nonneg_left this h
          _ = 8*β^2*g (c+1)+2*(g (c+1)*((c+1:ℕ):ℝ)^2) := by ring
          _ ≤ 8*β^2*1+2*(2*β^2) := by gcongr
          _ ≤ _ := by nlinarith [sq_nonneg β]
      · exact (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)).trans (by positivity)
    rcases le_total 0 (g (c+1)) with h | h
    · refine le_trans ?_ h5
      rw [sq]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ p2.le) h
      push_cast; linarith
    · exact (mul_nonpos_of_nonpos_of_nonneg h (by positivity)).trans (by positivity)
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [sum_range_succ']
    have h6 : ∑ c ∈ range N, g (c+1) ≤ 16*β^2*(1/(2*β+(0:ℕ))-1/(2*β+N)) := by
      refine (sum_le_sum fun c _ => h2 c).trans_eq ?_
      rw [← mul_sum,sum_range_sub' fun c : ℕ => 1/(2*β+(c:ℝ))]
    have h7 : 16*β^2*(1/(2*β+(0:ℕ))-1/(2*β+N)) ≤ 8*β := by
      have : 0 ≤ 1/(2*β+(N:ℝ)) := by positivity
      have e : 16*β^2*(1/(2*β+(0:ℕ))) = 8*β := by push_cast; field_simp; ring
      nlinarith [sq_nonneg β]
    linarith [h0 0]

#print axioms JointRanks.Degree.probe_mean
#print axioms JointRanks.Degree.reciprocal_square
#print axioms JointRanks.Degree.count_sum
#print axioms JointRanks.Degree.square_tail
end JointRanks.Degree
