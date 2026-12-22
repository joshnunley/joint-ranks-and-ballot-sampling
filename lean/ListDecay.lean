import Stationary
import Decimals

/-! Decay of the infinite optimal list. At a deep rank J the remaining gap is
much smaller than at an earlier rank L, while L exceeds any fixed multiple of
x_J/D_J. Ranks are counted from zero, so rank n carries x (n+1) and gap n. -/
noncomputable section
namespace JointRanks.Stationary
open Finset Real

theorem x_drop (J i : ℕ) : x (J+1) - i * gap J ≤ x (J+1+i) := by
  have ha : Antitone gap := antitone_nat_of_succ_le fun n => (gap_anti n).le
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 : gap (J+1+i) ≤ gap J := ha (by omega)
    have h2 : gap (J+1+i) = x (J+1+i) - x (J+1+i+1) := rfl
    rw [← add_assoc]
    push_cast
    linarith

theorem left_ge (J n : ℕ) : ∑ i ∈ range n, x (J+1+(i+1)) ≤ left (J+1) := by
  have h : left (J+1) = left (J+1+n) + ∑ i ∈ range n, x (J+1+(i+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := left_succ (J+1+n)
      rw [sum_range_succ,ih]
      change _ = left (J+1+n+1) + (_ + x (J+1+n+1))
      linarith
  linarith [left_pos (J+1+n)]

/-- x_J is at most a multiple of √J times D_J. -/
theorem x_over_gap {J n : ℕ} (hn : 0 < n) (h : J+1 ≤ n^2) : x (J+1) ≤ 2*n*gap J := by
  have h1 := left_ge J n
  rw [left_gap] at h1
  have h2 : ∑ i ∈ range n, (x (J+1) - ((i:ℝ)+1) * gap J) ≤ ∑ i ∈ range n, x (J+1+(i+1)) :=
    sum_le_sum fun i _ => by
      have := x_drop J (i+1)
      push_cast at this
      exact this
  have h3 : ∑ i ∈ range n, ((i:ℝ)+1) = n*(n+1)/2 := by
    clear h h1 h2 hn
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  rw [sum_sub_distrib,← sum_mul,h3] at h2
  simp only [sum_const,card_range,nsmul_eq_mul] at h2
  have hg := gap_pos J
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h' : (J:ℝ)+1 ≤ n^2 := by exact_mod_cast h
  have h4 : (n:ℝ) * x (J+1) ≤ n * (2*n*gap J) := by
    have h5 : ((J:ℝ)+1)*gap J ≤ n^2*gap J := mul_le_mul_of_nonneg_right h' hg.le
    have h6 : (n:ℝ)*(n+1)/2*gap J ≤ n^2*gap J := mul_le_mul_of_nonneg_right (by nlinarith) hg.le
    nlinarith
  exact le_of_mul_le_mul_left h4 (by linarith)

theorem x_not_small (s : ℕ) (hs : s ≤ 4) {i : ℕ} (hi : 9 ≤ i) : (s:ℝ)/2 * gap i ≤ x (i+1) := by
  induction s generalizing i with
  | zero => simpa using (x_pos (i+1)).le
  | succ s ih =>
    by_contra hlt
    push Not at hlt
    have h1 := ih (by omega) (i:=i+1) (by omega)
    have h2 : gap (i+1) = x (i+1) - x (i+2) := rfl
    have h3 := gap_step i
    have hg := gap_pos i
    have hx := x_pos (i+1)
    have hi' : (9:ℝ) ≤ i := by exact_mod_cast hi
    have hs' : (s:ℝ) ≤ 3 := by exact_mod_cast (by omega : s ≤ 3)
    have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    have h4 : gap (i+1) = gap i - x (i+1)/((i:ℝ)+1) := by linarith
    rw [show i+1+1 = i+2 from rfl] at h1
    have h5 : ((s:ℝ)/2+1) * gap (i+1) ≤ x (i+1) := by linarith
    rw [h4] at h5
    have h6 : x (i+1)/((i:ℝ)+1) ≤ ((s+1:ℕ):ℝ)/2*gap i/((i:ℝ)+1) :=
      div_le_div_of_nonneg_right hlt.le (by linarith)
    have h7 : ((s+1:ℕ):ℝ)/2*gap i/((i:ℝ)+1) ≤ ((s+1:ℕ):ℝ)/2*gap i/10 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    push_cast at hlt h6 h7
    nlinarith [mul_le_mul_of_nonneg_left (h6.trans h7) (by linarith : (0:ℝ) ≤ (s:ℝ)/2+1),
      mul_nonneg hs0 hg.le,mul_nonneg (mul_nonneg hs0 (sub_nonneg.mpr hs')) hg.le]

theorem gap_decay {a b : ℕ} (ha : 9 ≤ a) (hab : a ≤ b) : gap b * b^2 ≤ gap a * a^2 := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hb ih =>
    refine le_trans ?_ ih
    have h1 := x_not_small 4 le_rfl (i:=b) (by omega)
    have h3 := gap_step b
    have hg := gap_pos b
    have hb0 : (0:ℝ) < (b:ℝ)+1 := by positivity
    have h4 : gap (b+1) * ((b:ℝ)+1) = gap b * ((b:ℝ)+1) - x (b+1) := by
      rw [div_eq_iff hb0.ne'] at h3; linarith
    push_cast at h1 ⊢
    calc gap (b+1) * ((b:ℝ)+1)^2 = (gap (b+1) * ((b:ℝ)+1)) * ((b:ℝ)+1) := by ring
      _ = (gap b * ((b:ℝ)+1) - x (b+1)) * ((b:ℝ)+1) := by rw [h4]
      _ ≤ (gap b * ((b:ℝ)+1) - 2*gap b) * ((b:ℝ)+1) :=
          mul_le_mul_of_nonneg_right (by linarith) hb0.le
      _ ≤ _ := by nlinarith

/-- For every t there are ranks L < J at which the design of the strict gap fits. -/
theorem depth_exists (t : ℝ) : ∃ L J : ℕ, 2 ≤ L ∧ L < J ∧ t * x (J+1) < ((L:ℝ)-1) * gap J ∧
    ∑ i ∈ Icc 2 L, 1/gap i ≤ 1/gap J := by
  obtain ⟨K,hK⟩ := exists_nat_ge (2*|t|+2)
  have hK2 : 2 ≤ K := by
    have : (2:ℝ) ≤ K := by linarith [abs_nonneg t]
    exact_mod_cast this
  let n := 4*K^3+10
  have hn : 10 ≤ n := by simp only [n]; omega
  have hnK : 4*K^3 ≤ n := by simp only [n]; omega
  have hKn : K+2 ≤ n := by
    have : K ≤ K^3 := Nat.le_self_pow (by norm_num) K
    omega
  obtain ⟨J,hJ⟩ : ∃ J, n^2 = J+1 := ⟨n^2-1,by have : 0 < n^2 := by positivity
                                              omega⟩
  have hn' : (10:ℝ) ≤ n := by exact_mod_cast hn
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK2
  have hKn' : (K:ℝ)+2 ≤ n := by exact_mod_cast hKn
  have hnK' : 4*(K:ℝ)^3 ≤ n := by exact_mod_cast hnK
  have hJ' : (n:ℝ)^2 = J+1 := by exact_mod_cast hJ
  have hLJ : K*n < J := by
    have : (K:ℝ)*n < J := by nlinarith
    exact_mod_cast this
  have hL9 : 9 ≤ K*n := by nlinarith
  have hg := gap_pos J
  refine ⟨K*n,J,by omega,hLJ,?_,?_⟩
  · have h1 := x_over_gap (J:=J) (n:=n) (by omega) hJ.ge
    have h2 := x_pos (J+1)
    calc t * x (J+1) ≤ |t| * x (J+1) := mul_le_mul_of_nonneg_right (le_abs_self t) h2.le
      _ ≤ |t| * (2*n*gap J) := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
      _ = (2*(|t|)*n) * gap J := by ring
      _ < _ := by
          refine mul_lt_mul_of_pos_right ?_ hg
          push_cast
          nlinarith [mul_le_mul_of_nonneg_right hK (by linarith : (0:ℝ) ≤ n)]
  · have ha : Antitone gap := antitone_nat_of_succ_le fun n => (gap_anti n).le
    have h1 : ∑ i ∈ Icc 2 (K*n), 1/gap i ≤ ∑ _i ∈ Icc 2 (K*n), 1/gap (K*n) :=
      sum_le_sum fun i hi => one_div_le_one_div_of_le (gap_pos _) (ha (mem_Icc.mp hi).2)
    refine h1.trans ?_
    rw [sum_const,Nat.card_Icc,nsmul_eq_mul]
    have h2 : ((K*n+1-2:ℕ):ℝ) ≤ K*n := by exact_mod_cast (by omega : K*n+1-2 ≤ K*n)
    have hgL := gap_pos (K*n)
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [mul_one_div,div_le_div_iff₀ hgL hg,one_mul]
    have h3 := gap_decay hL9 hLJ.le
    have hJ0 : (0:ℝ) < (J:ℝ)^2 := by
      have : (0:ℝ) < J := by nlinarith
      positivity
    refine le_of_mul_le_mul_right ?_ hJ0
    have h4 : ((K:ℝ)*n)^3 ≤ (J:ℝ)^2 := by
      have h5 : (n:ℝ)^2 ≤ 2*J := by nlinarith
      have h6 : (n:ℝ)^4 ≤ 4*(J:ℝ)^2 := by nlinarith [sq_nonneg (n:ℝ)]
      have h7 : 4*(K:ℝ)^3*(n:ℝ)^3 ≤ n*(n:ℝ)^3 := mul_le_mul_of_nonneg_right hnK' (by positivity)
      nlinarith
    push_cast at h3
    calc _ = (K:ℝ)*n*(gap J * J^2) := by ring
      _ ≤ (K:ℝ)*n*(gap (K*n) * ((K:ℝ)*n)^2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = gap (K*n) * ((K:ℝ)*n)^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hgL.le

theorem gap_one : gap 1 = 2*gap 0 - 1 := by
  have h := gap_step 0
  have h1 := x_one
  rw [← gap_zero] at h1
  norm_num at h
  linarith

theorem x_two : x 2 = 2 - 3*gap 0 := by
  have h : gap 1 = x 1 - x 2 := rfl
  have h1 := x_one
  rw [← gap_zero] at h1
  linarith [gap_one]

theorem gap_sum (L : ℕ) : ∑ i ∈ Icc 2 L, gap i ≤ x 2 := by
  have h : ∀ n, ∑ i ∈ range n, gap (2+i) = x 2 - x (2+n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; unfold gap; rw [add_assoc]; ring
  rcases Nat.lt_or_ge L 2 with hL | hL
  · rw [Icc_eq_empty (by omega),sum_empty]; exact (x_pos 2).le
  · rw [← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,h]
    linarith [x_pos (2+(L+1-2))]

/-- The factors lost along the design have a sum below one. -/
theorem loss_small : x 2 * (1/gap 1 - 1/gap 0) < 1 := by
  have h0 := gap_pos 0
  have h1 := gap_pos 1
  have hV : (0.298:ℝ) < V 0 := by
    have := constant_digits.1
    norm_num at this ⊢
    linarith
  rw [div_sub_div _ _ h1.ne' h0.ne',← mul_div_assoc,div_lt_one (by positivity),x_two,gap_one]
  have hz := gap_zero
  have hx := x_pos 2
  rw [x_two] at hx
  have hg : 0.596 < gap 0 := by linarith
  nlinarith [mul_pos (sub_pos.mpr hg) (by linarith : 0 < 3.404 - gap 0)]

#print axioms JointRanks.Stationary.depth_exists
#print axioms JointRanks.Stationary.loss_small
end JointRanks.Stationary
