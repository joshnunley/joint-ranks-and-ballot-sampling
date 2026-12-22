import Moments
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Algebra.BigOperators.Associated

/-! No positive number is an integer multiple of every difference of the optimal list. If it
were, a large prime p would divide one of any two consecutive multipliers up to rank 2p. The
multipliers grow like exp(O(√i)), so there would be too few primes. -/
noncomputable section
namespace JointRanks.Stationary
open Finset Real Filter
open scoped Topology

/-- The recurrence for reciprocals, without denominators. -/
def Linked (N : ℕ → ℕ) : Prop := ∀ i : ℕ,
  (N (i+2):ℤ)*(2*(i+2)*N i-(i+1)*N (i+1)) = (i+2)*N i*N (i+1)

variable {N : ℕ → ℕ} {p : ℕ}

theorem small_multiple {a : ℕ} (h0 : 0 < a) (h1 : a < p) : ¬ (p:ℤ) ∣ (a:ℤ) := by
  rw [Int.natCast_dvd_natCast]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem middle_multiple {a : ℕ} (h0 : p < a) (h1 : a < 2*p) : ¬ (p:ℤ) ∣ (a:ℤ) := by
  rw [Int.natCast_dvd_natCast]
  rintro ⟨c,rfl⟩
  have h2 : c < 2 := by
    by_contra h; push Not at h
    have := Nat.mul_le_mul_left p h
    omega
  interval_cases c <;> omega

theorem prime_absent (hN : Linked N) (hp : p.Prime) (h0 : ¬ (p:ℤ) ∣ N 0) (h1 : ¬ (p:ℤ) ∣ N 1)
    (j : ℕ) (hj : j < p) : ¬ (p:ℤ) ∣ N j := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j with
    | 0 => exact h0
    | 1 => exact h1
    | i+2 =>
      intro h
      have h2 : (p:ℤ) ∣ (i+2)*N i*N (i+1) := by rw [← hN i]; exact h.mul_right _
      rcases hp'.dvd_or_dvd h2 with h3 | h3
      · rcases hp'.dvd_or_dvd h3 with h4 | h4
        · exact small_multiple (p:=p) (a:=i+2) (by omega) hj (by push_cast; exact h4)
        · exact ih i (by omega) (by omega) h4
      · exact ih (i+1) (by omega) (by omega) h3

theorem prime_pair (hN : Linked N) (hp : p.Prime) (h2p : 2 ≤ p) (h0 : ¬ (p:ℤ) ∣ N 0)
    (h1 : ¬ (p:ℤ) ∣ N 1) (j : ℕ) (hj : p ≤ j) (hj2 : j < 2*p) :
    (p:ℤ) ∣ N j ∨ (p:ℤ) ∣ N (j+1) := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  induction j, hj using Nat.le_induction with
  | base =>
    left
    obtain ⟨i,rfl⟩ : ∃ i, p = i+2 := ⟨p-2,by omega⟩
    have h2 := hN i
    have h3 : ((i+2:ℕ):ℤ) ∣ N (i+2)*(2*(i+2)*N i-(i+1)*N (i+1)) := by
      rw [h2]; push_cast; exact ⟨N i*N (i+1),by ring⟩
    rcases hp'.dvd_or_dvd h3 with h4 | h4
    · exact h4
    · exfalso
      have h5 : ((i+2:ℕ):ℤ) ∣ (i+1)*N (i+1) := by
        have h6 : ((i+2:ℕ):ℤ) ∣ 2*(i+2)*N i := by push_cast; exact ⟨2*N i,by ring⟩
        have := dvd_sub h6 h4
        simpa using this
      rcases hp'.dvd_or_dvd h5 with h6 | h6
      · exact small_multiple (p:=i+2) (a:=i+1) (by omega) (by omega) (by push_cast at h6 ⊢; exact h6)
      · exact prime_absent hN hp h0 h1 (i+1) (by omega) h6
  | succ j hj ih =>
    rcases em ((p:ℤ) ∣ N (j+1)) with h | h
    · exact .inl h
    right
    have h2 : (p:ℤ) ∣ N j := (ih (by omega)).resolve_right h
    have h3 : (p:ℤ) ∣ N (j+2)*(2*(j+2)*N j-(j+1)*N (j+1)) := by
      rw [hN j]; exact (h2.mul_left _).mul_right _
    rcases hp'.dvd_or_dvd h3 with h4 | h4
    · exact h4
    · exfalso
      have h5 : (p:ℤ) ∣ (j+1)*N (j+1) := by
        have := dvd_sub (h2.mul_left (2*((j:ℤ)+2))) h4
        simpa using this
      rcases hp'.dvd_or_dvd h5 with h6 | h6
      · exact middle_multiple (p:=p) (a:=j+1) (by omega) hj2 (by push_cast; exact h6)
      · exact h h6

/-- Primes in one dyadic block. -/
def block (k : ℕ) : Finset ℕ := (Ioc (2^k) (2^(k+1))).filter Nat.Prime

theorem block_few (hN : Linked N) (hpos : ∀ i, 0 < N i) {k : ℕ} (hk0 : N 0 ≤ 2^k) (hk1 : N 1 ≤ 2^k)
    (_hk : 1 ≤ k) : ((block k).card:ℝ)*log 2 ≤ log (N (2^(k+1)))+log (N (2^(k+1)+1)) := by
  set j := 2^(k+1) with hj
  have hdiv : ∏ p ∈ block k, p ∣ N j*N (j+1) := by
    refine prod_primes_dvd _ (fun p hp => (mem_filter.mp hp).2.prime) fun p hp => ?_
    obtain ⟨h1,h2⟩ := mem_filter.mp hp
    rw [mem_Ioc] at h1
    have h3 : 2^(k+1) = 2*2^k := by rw [pow_succ]; ring
    have h4 := prime_pair hN h2 h2.two_le (small_multiple (hpos 0) (by omega))
      (small_multiple (hpos 1) (by omega)) j h1.2 (by omega)
    rw [Int.natCast_dvd_natCast,Int.natCast_dvd_natCast] at h4
    exact h4.elim (fun h => h.mul_right _) fun h => h.mul_left _
  have h0 : (0:ℝ) < N j := Nat.cast_pos.mpr (hpos _)
  have h1 : (0:ℝ) < N (j+1) := Nat.cast_pos.mpr (hpos _)
  have h2 : ((∏ p ∈ block k, p : ℕ):ℝ) ≤ N j*N (j+1) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (hpos _) (hpos _)) hdiv
  have h3 (p) (hp : p ∈ block k) : (2:ℝ) ≤ p := by
    exact_mod_cast (mem_filter.mp hp).2.two_le
  rw [← log_mul h0.ne' h1.ne']
  refine le_trans ?_ (log_le_log (by
    push_cast; exact prod_pos fun p hp => by linarith [h3 p hp]) h2)
  push_cast
  rw [log_prod fun p hp => by linarith [h3 p hp],← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun p hp => log_le_log two_pos (h3 p hp)

/-- Too few primes would make the sum of their reciprocals finite. -/
theorem primes_many {c : ℝ} (hc : ∀ᶠ k : ℕ in atTop, ((block k).card:ℝ) ≤ c*√(2^(k+1))) : False := by
  refine not_summable_one_div_on_primes ?_
  set f : ℕ → ℝ := Set.indicator {p : ℕ | p.Prime} fun n => (1:ℝ)/n with hf
  have hf0 (n) : 0 ≤ f n := Set.indicator_nonneg (fun _ _ => by positivity) n
  obtain ⟨K,hK⟩ := eventually_atTop.mp hc
  set ρ : ℝ := 1/√2 with hρ
  have hs2 : 1 < √2 := by rw [lt_sqrt] <;> norm_num
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by rw [hρ,div_lt_one (by positivity)]; exact hs2
  have hc0 : 0 ≤ c := by
    have h1 := hK K le_rfl
    have h2 : (0:ℝ) < √(2^(K+1)) := by positivity
    by_contra h; push Not at h
    have := mul_neg_of_neg_of_pos h h2
    linarith [Nat.cast_nonneg (α:=ℝ) (block K).card]
  have hblock (k) (hk : K ≤ k) : ∑ n ∈ Ico (2^k+1) (2^(k+1)+1), f n ≤ c*√2*ρ^k := by
    have h1 : ∑ n ∈ Ico (2^k+1) (2^(k+1)+1), f n ≤ ((block k).card:ℝ)*(1/2^k) := by
      have h2 : Ico (2^k+1) (2^(k+1)+1) = Ioc (2^k) (2^(k+1)) := by
        ext n; simp only [mem_Ico,mem_Ioc]; omega
      rw [h2,hf]
      simp only [Set.indicator_apply,Set.mem_ofPred_eq]
      rw [← sum_filter,← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun n hn => ?_
      have h3 := (mem_Ioc.mp (mem_filter.mp hn).1).1
      have h4 : ((2:ℝ)^k) ≤ n := by exact_mod_cast h3.le
      exact one_div_le_one_div_of_le (by positivity) h4
    refine h1.trans ((mul_le_mul_of_nonneg_right (hK k hk) (by positivity)).trans (le_of_eq ?_))
    have h5 : √((2:ℝ)^(k+1)) = √2^k*√2 := by
      rw [pow_succ,sqrt_mul (by positivity)]
      congr 1
      rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity),← mul_pow,mul_self_sqrt (by norm_num)]
    have h6 : ((2:ℝ)^k) = √2^k*√2^k := by rw [← mul_pow,mul_self_sqrt (by norm_num)]
    rw [h5,h6,hρ,div_pow,one_pow]
    field_simp
  have hgeo := summable_geometric_of_lt_one hρ0 hρ1
  have hpart (i : ℕ) : ∑ n ∈ range (2^(K+i)+1), f n ≤
      ∑ n ∈ range (2^K+1), f n+c*√2*∑ k ∈ range i, ρ^(K+k) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : 2^(K+i)+1 ≤ 2^(K+(i+1))+1 := by
        have := Nat.pow_le_pow_right two_pos (show K+i ≤ K+(i+1) by omega)
        omega
      rw [← sum_range_add_sum_Ico _ h1,sum_range_succ (fun k => ρ^(K+k)) i,mul_add]
      have h2 := hblock (K+i) (by omega)
      rw [show K+(i+1) = K+i+1 by ring]
      linarith
  refine summable_of_sum_range_le (c:=∑ n ∈ range (2^K+1), f n+c*√2*∑' k, ρ^k) hf0 fun n => ?_
  have h1 : n ≤ 2^(K+n)+1 := by
    have h2 := Nat.lt_two_pow_self (n:=n)
    have := Nat.pow_le_pow_right two_pos (show n ≤ K+n by omega)
    omega
  refine (sum_le_sum_of_subset_of_nonneg (range_mono h1) fun _ _ _ => hf0 _).trans
    ((hpart n).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity))))
  refine le_trans (sum_le_sum fun k _ => ?_) (hgeo.sum_le_tsum (range n) fun _ _ => by positivity)
  exact pow_le_pow_of_le_one hρ0 hρ1.le (by omega)

/-- Logarithmic size of the multipliers. -/
theorem multiplier_growth {t : ℝ} (ht : 0 < t) (h : ∀ i, t = N i*gap i) :
    ∃ c : ℝ, ∀ᶠ n : ℕ in atTop, log (N n) ≤ c+3*√(n:ℝ) := by
  have hp := peak_pos
  refine ⟨log (2*t/peak),?_⟩
  filter_upwards [gap_limit.eventually_const_lt (show peak/2 < peak by linarith),
    eventually_gt_atTop 0] with n h1 h2
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h2
  have hg := gap_pos n
  have hr : 0 < √(n:ℝ) := sqrt_pos.mpr hn
  have hN : (0:ℝ) < N n := by
    have h3 := h n
    by_contra h4; push Not at h4
    nlinarith
  have h3 : √√(n:ℝ) ≤ exp √(n:ℝ) := by
    have h4 := add_one_le_exp √(n:ℝ)
    have h5 := sq_sqrt hr.le
    nlinarith [sq_nonneg (√√(n:ℝ)-1),sqrt_nonneg √(n:ℝ)]
  have h4 : exp (2*√(n:ℝ)-1)*√√(n:ℝ) ≤ exp (3*√(n:ℝ)) := by
    calc _ ≤ exp (2*√(n:ℝ))*exp √(n:ℝ) := by gcongr; linarith
      _ = _ := by rw [← exp_add]; congr 1; ring
  have h5 : peak/2 < exp (3*√(n:ℝ))*gap n := h1.trans_le (mul_le_mul_of_nonneg_right h4 hg.le)
  have h6 : (N n:ℝ) ≤ 2*t/peak*exp (3*√(n:ℝ)) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    have h7 := mul_lt_mul_of_pos_left h5 hN
    have h8 := h n
    nlinarith [exp_pos (3*√(n:ℝ))]
  refine (log_le_log hN h6).trans_eq ?_
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp]

/-- Some difference does not divide t. -/
theorem not_integral {t : ℝ} (ht : 0 < t) (hrec : ∀ n : ℕ,
    gap (n+2) = 2*gap (n+1)-((n:ℝ)+1)/((n:ℝ)+2)*gap n) : ∃ i, ∀ n : ℕ, t ≠ n*gap i := by
  by_contra hcon
  push Not at hcon
  choose N hN using hcon
  have hpos (i) : 0 < N i := by
    rcases Nat.eq_zero_or_pos (N i) with h | h
    · have := hN i; rw [h] at this; simp at this; exact absurd this ht.ne'
    · exact h
  have hlink : Linked N := by
    intro i
    have a0 : (0:ℝ) < N i := Nat.cast_pos.mpr (hpos _)
    have a1 : (0:ℝ) < N (i+1) := Nat.cast_pos.mpr (hpos _)
    have a2 : (0:ℝ) < N (i+2) := Nat.cast_pos.mpr (hpos _)
    have g0 : gap i = t/N i := by rw [eq_div_iff a0.ne']; linarith [hN i]
    have g1 : gap (i+1) = t/N (i+1) := by rw [eq_div_iff a1.ne']; linarith [hN (i+1)]
    have g2 : gap (i+2) = t/N (i+2) := by rw [eq_div_iff a2.ne']; linarith [hN (i+2)]
    have h := hrec i
    rw [g0,g1,g2] at h
    have hi : (i:ℝ)+2 ≠ 0 := by positivity
    field_simp at h
    have h2 : (N (i+2):ℝ)*(2*(i+2)*N i-(i+1)*N (i+1)) = (i+2)*N i*N (i+1) := by linarith
    exact_mod_cast h2
  obtain ⟨c,hc⟩ := multiplier_growth ht hN
  refine primes_many (c:=8/log 2) ?_
  have hjt : Tendsto (fun k : ℕ => 2^(k+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hjt.eventually hc,((tendsto_add_atTop_nat 1).comp hjt).eventually hc,
    (root_atTop.comp hjt).eventually_ge_atTop (c+2),eventually_ge_atTop (max (N 0) (max (N 1) 1))]
    with k h1 h2 h3 h4
  have h5 : k ≤ 2^k := Nat.lt_two_pow_self.le
  have h6 := block_few hlink hpos (k:=k) (((le_max_left _ _).trans h4).trans h5)
    (((le_max_left _ _).trans ((le_max_right _ _).trans h4)).trans h5)
    ((le_max_right _ _).trans ((le_max_right _ _).trans h4))
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  simp only [Function.comp_apply] at h1 h2 h3
  have h7 : √((2^(k+1)+1:ℕ):ℝ) ≤ √((2^(k+1):ℕ):ℝ)+1 := by
    rw [sqrt_le_iff]
    have := sq_sqrt (Nat.cast_nonneg (α:=ℝ) (2^(k+1)))
    refine ⟨by positivity,?_⟩
    push_cast at this ⊢
    nlinarith [sqrt_nonneg ((2:ℝ)^(k+1))]
  push_cast at h1 h2 h3 h6 h7 ⊢
  linarith

#print axioms JointRanks.Stationary.not_integral
end JointRanks.Stationary
