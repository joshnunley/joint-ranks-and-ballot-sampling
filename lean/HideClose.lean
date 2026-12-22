import HideRepair

/-! Two measures that nearly agree can be changed a little so that the errors that remain
have one sign and are small relative to every pattern probability. -/
noncomputable section
namespace JointRanks.Hide
open Finset JointRanks.Degree
variable {ι : Type} [Fintype ι] {x a c : ι → ℝ} {n : ℕ} {ε S : ℝ}

/-- Size of the disagreement on one pattern. -/
def miss (n : ℕ) (x a c : ι → ℝ) (j : ℕ) : ℝ := |mom c x j (n-j) - mom a x (j+1) (n-j)|

def lift₁ (n : ℕ) (x a c : ι → ℝ) (j : Fin (n+1)) : ℝ := miss n x a c j/pat n j (spotAt n j)

def left₁ (n : ℕ) (x a c : ι → ℝ) (j : Fin (n+1)) : ℝ :=
  miss n x a c j + ∑ i, lift₁ n x a c i*pat n j (spotAt n i)

def lift₂ (n : ℕ) (ε : ℝ) (x a c : ι → ℝ) (j : Fin (n+1)) : ℝ :=
  ((j.val:ℝ)+1)*left₁ n x a c j/(ε*pat n j (spotAt n j))

def excessMass (n : ℕ) (ε : ℝ) (x a c : ι → ℝ) : ℝ :=
  ∑ j, (lift₂ n ε x a c j+lift₁ n x a c j)/spotAt n j

theorem lift₁_nonneg (j : Fin (n+1)) : 0 ≤ lift₁ n x a c j :=
  div_nonneg (abs_nonneg _) (pat_pos n j j).le

theorem left₁_nonneg (j : Fin (n+1)) : 0 ≤ left₁ n x a c j :=
  add_nonneg (abs_nonneg _) (sum_nonneg fun i _ => mul_nonneg (lift₁_nonneg i) (pat_pos n j i).le)

theorem lift₂_nonneg (hε : 0 < ε) (j : Fin (n+1)) : 0 ≤ lift₂ n ε x a c j :=
  div_nonneg (mul_nonneg (by positivity) (left₁_nonneg j)) (mul_pos hε (pat_pos n j j)).le

theorem excessMass_nonneg (hε : 0 < ε) : 0 ≤ excessMass n ε x a c :=
  sum_nonneg fun j _ => div_nonneg (add_nonneg (lift₂_nonneg hε j) (lift₁_nonneg j))
    (spotAt_facts n j).1.le

theorem root_facts (j : ℕ) : 0 ≤ √((j:ℝ)+1) ∧ √((j:ℝ)+1)*√((j:ℝ)+1) = (j:ℝ)+1 ∧
    √((j:ℝ)+1) ≤ (j:ℝ)+1 ∧ 1 ≤ √((j:ℝ)+1) := by
  have h0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have h1 := Real.mul_self_sqrt (by linarith : 0 ≤ (j:ℝ)+1)
  have h2 : 1 ≤ √((j:ℝ)+1) := by
    have := Real.sqrt_le_sqrt (by linarith : (1:ℝ) ≤ (j:ℝ)+1)
    rwa [Real.sqrt_one] at this
  exact ⟨Real.sqrt_nonneg _,h1,by nlinarith,h2⟩

/-- The added mass is of the order of the disagreement times n/ε. -/
theorem excessMass_le (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hS : ∑ j : Fin (n+1), ((j.val:ℝ)+1)*(n.choose j*miss n x a c j) ≤ S) :
    excessMass n ε x a c ≤ 144*((n:ℝ)+2)*S/ε := by
  have hE (j : Fin (n+1)) : 0 ≤ (n.choose j:ℝ)*miss n x a c j :=
    mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have hu (j : Fin (n+1)) : lift₁ n x a c j ≤ 8*√((j.val:ℝ)+1)*(n.choose j*miss n x a c j) := by
    have h1 := mul_le_mul_of_nonneg_left (pat_mode n j) (abs_nonneg
      (mom c x j (n-j) - mom a x (j+1) (n-j)))
    unfold lift₁ miss
    calc _ = |mom c x j (n-j) - mom a x (j+1) (n-j)| *(1/pat n j (spotAt n j)) := by ring
      _ ≤ _ := h1
      _ = _ := by ring
  have h1 : ∑ j : Fin (n+1), √((j.val:ℝ)+1)*(n.choose j*left₁ n x a c j) ≤ 17*S := by
    have h2 : ∑ j : Fin (n+1), √((j.val:ℝ)+1)*(n.choose j*left₁ n x a c j) =
        ∑ j : Fin (n+1), √((j.val:ℝ)+1)*(n.choose j*miss n x a c j) +
        ∑ i : Fin (n+1), lift₁ n x a c i*
          ∑ j : Fin (n+1), √((j.val:ℝ)+1)*chance n (spotAt n i) j := by
      have hswap : ∑ i : Fin (n+1), lift₁ n x a c i*
          ∑ j : Fin (n+1), √((j.val:ℝ)+1)*chance n (spotAt n i) j = ∑ j : Fin (n+1), ∑ i : Fin (n+1),
            lift₁ n x a c i*(√((j.val:ℝ)+1)*chance n (spotAt n i) j) := by
        simp only [mul_sum]; exact sum_comm
      rw [hswap,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      unfold left₁
      rw [mul_add,mul_add,mul_sum,mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [← pat_chance]; ring
    rw [h2]
    have h3 : ∑ j : Fin (n+1), √((j.val:ℝ)+1)*(n.choose j*miss n x a c j) ≤ S :=
      (sum_le_sum fun (j : Fin (n+1)) _ => mul_le_mul_of_nonneg_right (root_facts j.val).2.2.1 (hE j)).trans hS
    have h4 : ∑ i : Fin (n+1), lift₁ n x a c i*
        ∑ j : Fin (n+1), √((j.val:ℝ)+1)*chance n (spotAt n i) j ≤ 16*S := by
      calc _ ≤ ∑ i : Fin (n+1), 16*(((i.val:ℝ)+1)*(n.choose i*miss n x a c i)) := by
            refine sum_le_sum fun i _ => ?_
            obtain ⟨r0,r1,_,_⟩ := root_facts i
            calc _ ≤ (8*√((i.val:ℝ)+1)*(n.choose i*miss n x a c i))*(2*√((i.val:ℝ)+1)) :=
                  mul_le_mul (hu i) (root_mean n i) (sum_nonneg fun j _ => mul_nonneg
                    (Real.sqrt_nonneg _) (chance_nonneg (spotAt_facts n i).1.le
                      (spotAt_facts n i).2.le _)) (mul_nonneg (by positivity) (hE i))
              _ = 16*((√((i.val:ℝ)+1)*√((i.val:ℝ)+1))*(n.choose i*miss n x a c i)) := by ring
              _ = _ := by rw [r1]
        _ = 16*∑ i : Fin (n+1), ((i.val:ℝ)+1)*(n.choose i*miss n x a c i) := by rw [mul_sum]
        _ ≤ _ := by linarith
    linarith
  have hS0 : 0 ≤ S := (sum_nonneg fun j _ => mul_nonneg (by positivity) (hE j)).trans hS
  have hterm (j : Fin (n+1)) : (lift₂ n ε x a c j+lift₁ n x a c j)/spotAt n j ≤
      ((n:ℝ)+2)*(8/ε*(√((j.val:ℝ)+1)*(n.choose j*left₁ n x a c j)) +
        8*(((j.val:ℝ)+1)*(n.choose j*miss n x a c j))) := by
    have hj : (0:ℝ) < (j.val:ℝ)+1 := by positivity
    have e1 : (lift₂ n ε x a c j+lift₁ n x a c j)/spotAt n j =
        ((n:ℝ)+2)*(1/ε*(left₁ n x a c j*(1/pat n j (spotAt n j)))+lift₁ n x a c j/((j.val:ℝ)+1)) := by
      have := pat_pos n j j
      unfold lift₂
      have h5 : (0:ℝ) < (n:ℝ)+2 := by positivity
      rw [show spotAt n j = ((j.val:ℝ)+1)/((n:ℝ)+2) from rfl] at this ⊢
      field_simp
    rw [e1]
    have h6 := mul_le_mul_of_nonneg_left (pat_mode n j) (left₁_nonneg (x:=x) (a:=a) (c:=c) j)
    have h7 : lift₁ n x a c j/((j.val:ℝ)+1) ≤ 8*(((j.val:ℝ)+1)*(n.choose j*miss n x a c j)) := by
      rw [div_le_iff₀ hj]
      refine (hu j).trans ?_
      have h8 := (root_facts j).2.2.1
      have h9 := hE j
      have h10 : √((j.val:ℝ)+1) ≤ ((j.val:ℝ)+1)*((j.val:ℝ)+1) := by
        have : (1:ℝ) ≤ (j.val:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) j.val]
        nlinarith
      calc _ = 8*(√((j.val:ℝ)+1)*(n.choose j*miss n x a c j)) := by ring
        _ ≤ 8*((((j.val:ℝ)+1)*((j.val:ℝ)+1))*(n.choose j*miss n x a c j)) := by gcongr
        _ = _ := by ring
    have h11 : 1/ε*(left₁ n x a c j*(1/pat n j (spotAt n j))) ≤
        8/ε*(√((j.val:ℝ)+1)*(n.choose j*left₁ n x a c j)) := by
      calc _ ≤ 1/ε*(left₁ n x a c j*(8*√((j.val:ℝ)+1)*n.choose j)) := by gcongr
        _ = _ := by ring
    gcongr
  calc _ ≤ ∑ j : Fin (n+1), ((n:ℝ)+2)*(8/ε*(√((j.val:ℝ)+1)*(n.choose j*left₁ n x a c j)) +
        8*(((j.val:ℝ)+1)*(n.choose j*miss n x a c j))) := sum_le_sum fun j _ => hterm j
    _ = ((n:ℝ)+2)*(8/ε*(∑ j : Fin (n+1), √((j.val:ℝ)+1)*(n.choose j*left₁ n x a c j)) +
        8*(∑ j : Fin (n+1), ((j.val:ℝ)+1)*(n.choose j*miss n x a c j))) := by
      rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ ((n:ℝ)+2)*(8/ε*(17*S)+8*S) := by gcongr
    _ ≤ ((n:ℝ)+2)*(8/ε*(17*S)+8/ε*S) := by
      have : (8:ℝ) ≤ 8/ε := by rw [le_div_iff₀ hε]; linarith
      gcongr
    _ = _ := by ring

theorem mom_sum {κ : Type} [Fintype κ] (w : ι → ℝ) (w' : κ → ℝ) (x : ι → ℝ) (y : κ → ℝ) (Z : ℝ)
    (j k : ℕ) : mom (fun i => Sum.elim w w' i/Z) (Sum.elim x y) j k =
      (mom w x j k+mom w' y j k)/Z := by
  unfold mom
  rw [Fintype.sum_sum_type,add_div,sum_div,sum_div]
  congr 1 <;> exact sum_congr rfl fun i _ => by simp only [Sum.elim_inl,Sum.elim_inr]; ring

theorem lift_total (hS : ∑ j : Fin (n+1), ((j.val:ℝ)+1)*(n.choose j*miss n x a c j) ≤ S) :
    ∑ j, lift₁ n x a c j ≤ 8*S := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hS (by norm_num))
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hm : 0 ≤ miss n x a c j := abs_nonneg _
  have h1 := mul_le_mul_of_nonneg_left (pat_mode n j) hm
  unfold lift₁
  calc _ = miss n x a c j*(1/pat n j (spotAt n j)) := by ring
    _ ≤ _ := h1
    _ ≤ miss n x a c j*(8*((j.val:ℝ)+1)*n.choose j) := by
      have := (root_facts j.val).2.2.1
      gcongr
    _ = _ := by ring

theorem mom_binomial (w x : ι → ℝ) (n p q : ℕ) :
    ∑ j : Fin (n+1), (n.choose j:ℝ)*mom w x (j+p) (n-j+q) = mom w x p q := by
  unfold mom
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h := chance_sum n (x i)
  rw [Finset.sum_range] at h
  calc _ = ∑ j : Fin (n+1), chance n (x i) j*(w i*(x i^p*(1-x i)^q)) := by
        refine sum_congr rfl fun j _ => ?_
        unfold chance
        rw [pow_add,pow_add]; ring
    _ = _ := by rw [← sum_mul,h,one_mul]

/-- The two total masses differ by little. -/
theorem miss_total (hS : ∑ j : Fin (n+1), ((j.val:ℝ)+1)*(n.choose j*miss n x a c j) ≤ S) :
    mom a x 1 0-mom c x 0 0 ≤ S := by
  rw [← mom_binomial a x n 1 0,← mom_binomial c x n 0 0,← sum_sub_distrib]
  refine le_trans (sum_le_sum fun j _ => ?_) hS
  have h1 : 0 ≤ (n.choose j:ℝ)*miss n x a c j := mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  have h2 : mom a x (j+1) (n-j)-mom c x j (n-j) ≤ miss n x a c j := by
    unfold miss; rw [abs_sub_comm]; exact le_abs_self _
  calc _ = (n.choose j:ℝ)*(mom a x (j+1) (n-j)-mom c x j (n-j)) := by simp only [add_zero]; ring
    _ ≤ (n.choose j:ℝ)*miss n x a c j := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ ≤ _ := le_mul_of_one_le_left h1 (by linarith [Nat.cast_nonneg (α:=ℝ) j.val])

/-- The repaired measures. -/
theorem repair (h : Pair x a c) (n : ℕ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hS : ∑ j : Fin (n+1), ((j.val:ℝ)+1)*(n.choose j*miss n x a c j) ≤ S) :
    ∃ (a' c' : ι ⊕ Fin (n+1) → ℝ) (M : ℝ), 0 ≤ M ∧ M ≤ 144*((n:ℝ)+2)*S/ε ∧
      Pair (Sum.elim x (spotAt n)) a' c' ∧
      (∀ j k, j+k+1 = n+1 → Close ε (Sum.elim x (spotAt n)) a' c' j k) ∧
      (∀ i, c' (.inl i) = c i/(1+M)) ∧ ∑ j, c' (.inr j) ≤ M ∧
      mom a' (Sum.elim x (spotAt n)) 1 0-mom c' (Sum.elim x (spotAt n)) 0 0 ≤ 9*S := by
  set M := excessMass n ε x a c with hM
  have hM0 : 0 ≤ M := excessMass_nonneg hε
  have hZ : 0 < 1+M := by linarith
  let r := lift₂ n ε x a c
  let u := lift₁ n x a c
  have hr (j) : 0 ≤ r j := lift₂_nonneg hε j
  have hu (j) : 0 ≤ u j := lift₁_nonneg j
  have hy := spotAt_facts n
  have hrM : ∑ j, r j ≤ M := sum_le_sum fun j _ => by
    rw [le_div_iff₀ (hy j).1]
    have := mul_le_of_le_one_right (hr j) (hy j).2.le
    linarith [hu j]
  refine ⟨fun i => Sum.elim a (fun j => (r j+u j)/spotAt n j) i/(1+M),
    fun i => Sum.elim c r i/(1+M),M,hM0,excessMass_le hε hε1 hS,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rintro (i | j); exacts [h.low i,(hy j).1.le]
  · rintro (i | j); exacts [h.high i,(hy j).2.le]
  · rintro (i | j)
    · exact div_nonneg (h.law i) hZ.le
    · exact div_nonneg (div_nonneg (add_nonneg (hr j) (hu j)) (hy j).1.le) hZ.le
  · rintro (i | j); exacts [div_nonneg (h.alt i) hZ.le,div_nonneg (hr j) hZ.le]
  · rw [← sum_div,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    rw [h.total]
    exact div_self hZ.ne'
  · rw [← sum_div,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    exact div_pos (add_pos_of_pos_of_nonneg h.some (sum_nonneg fun j _ => hr j)) hZ
  · rw [← sum_div,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    exact (div_le_one hZ).mpr (add_le_add h.most hrM)
  · intro j k hjk
    have hjn : j < n+1 := by omega
    obtain rfl : k = n-j := by omega
    let J : Fin (n+1) := ⟨j,hjn⟩
    have e1 : mom (fun j => (r j+u j)/spotAt n j) (spotAt n) (j+1) (n-j) =
        ∑ i, r i*pat n j (spotAt n i) + ∑ i, u i*pat n j (spotAt n i) := by
      unfold mom pat
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have := (hy i).1.ne'
      rw [pow_succ]
      field_simp
    have e2 : mom r (spotAt n) j (n-j) = ∑ i, r i*pat n j (spotAt n i) := rfl
    have hp := pat_pos n j
    have h1 : miss n x a c j ≤ ∑ i, u i*pat n j (spotAt n i) := by
      refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun i => u i*pat n j (spotAt n i))
        (fun i _ => mul_nonneg (hu i) (hp i).le) (mem_univ J))
      exact (div_mul_cancel₀ _ (hp J).ne').symm
    have h2 : ((j:ℝ)+1)*left₁ n x a c J ≤ ε*∑ i, r i*pat n j (spotAt n i) := by
      have h3 := single_le_sum (f:=fun i => r i*pat n j (spotAt n i))
        (fun i _ => mul_nonneg (hr i) (hp i).le) (mem_univ J)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 hε.le)
      have := (hp J).ne'
      change _ = ε*(((j:ℝ)+1)*left₁ n x a c J/(ε*pat n j (spotAt n J))*pat n j (spotAt n J))
      field_simp
    have h4 : left₁ n x a c J = miss n x a c j+∑ i, u i*pat n j (spotAt n i) := rfl
    have h5 := abs_le.mp (le_refl (miss n x a c j))
    have hma := mom_nonneg h.low h.high h.law (j+1) (n-j)
    have hu0 : 0 ≤ ∑ i, u i*pat n j (spotAt n i) :=
      sum_nonneg fun i _ => mul_nonneg (hu i) (hp i).le
    have h6 : mom c x j (n-j) - mom a x (j+1) (n-j) ≤ miss n x a c j := le_abs_self _
    have h7 : -(mom c x j (n-j) - mom a x (j+1) (n-j)) ≤ miss n x a c j := neg_le_abs _
    unfold Close
    rw [mom_sum,mom_sum,e1,e2]
    constructor
    · exact div_le_div_of_nonneg_right (by linarith) hZ.le
    · rw [← sub_div,← mul_div_assoc,← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hZ.le
      have h8 : ((j:ℝ)+1)*(mom a x (j+1) (n-j) + (∑ i, r i*pat n j (spotAt n i) +
          ∑ i, u i*pat n j (spotAt n i)) - (mom c x j (n-j) + ∑ i, r i*pat n j (spotAt n i))) ≤
          ((j:ℝ)+1)*left₁ n x a c J := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [h4]; linarith
      have h9 := mul_nonneg hε.le hma
      have h10 := mul_nonneg hε.le hu0
      linarith
  · intro i; rfl
  · change ∑ j, r j/(1+M) ≤ M
    rw [← sum_div,div_le_iff₀ hZ]
    nlinarith
  · have hS0 : 0 ≤ S := (sum_nonneg fun j _ => mul_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))).trans hS
    have e1 : mom (fun j => (r j+u j)/spotAt n j) (spotAt n) 1 0 =
        mom r (spotAt n) 0 0+∑ j, u j := by
      unfold mom
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have := (hy j).1.ne'
      simp only [pow_one,pow_zero,mul_one]
      field_simp
    have h1 := miss_total hS
    have h2 : ∑ j, u j ≤ 8*S := lift_total hS
    rw [mom_sum,mom_sum,e1,← sub_div,div_le_iff₀ hZ]
    nlinarith

#print axioms JointRanks.Hide.repair
end JointRanks.Hide
