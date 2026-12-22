import HideWeight

/-! A high moment of the likelihood ratio on one ballot. Write D for a bound on the
relative errors and Δ for the difference between the common weight and the weight in the
election that favors a name. Both follow the same splitting rule, so the second moment
of the ratio can be carried along a read. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv
variable {L b d : ℕ} {P α : ℕ → ℕ → ℝ} {K p D : ℝ}

/-- Difference of the two weights when the favored name is seen. -/
def gapOf (K : ℝ) (P α : ℕ → ℕ → ℝ) (j k : ℕ) : ℝ := P (j+1) k-K*α j k

/-- Weight of the ways to meet the favored name among d positions. -/
def meet (d : ℕ) (K : ℝ) (P α : ℕ → ℕ → ℝ) (j k : ℕ) : ℝ :=
  j*gapOf K P α (j-1) k+((d:ℝ)-j-k)*gapOf K P α j k

/-- Growth of the moment on one ballot. -/
def growth (d : ℕ) (K p D : ℝ) (P α : ℕ → ℕ → ℝ) : ℝ := p^2*D*(1+d/(K-d))*(d*gapOf K P α 0 0)/K

def momentP (d : ℕ) (K p D : ℝ) (P α : ℕ → ℕ → ℝ) (j k : ℕ) : ℝ :=
  P j k+p^2*D*(1+d/(K-d))*meet d K P α j k/K

def momentA (K p D : ℝ) (P α : ℕ → ℕ → ℝ) (j k : ℕ) : ℝ :=
  (P (j+1) k-p*gapOf K P α j k+p^2*D*gapOf K P α j k)/K

structure Modest (d : ℕ) (K p D : ℝ) (P α : ℕ → ℕ → ℝ) : Prop where
  order : 1 ≤ p
  error : 0 ≤ D
  small : p*D ≤ 1
  room : 2*(d:ℝ) < K
  sign : ∀ j k, j+k+1 ≤ d → K*α j k ≤ P (j+1) k
  close : ∀ j k, j+k+1 ≤ d → gapOf K P α j k ≤ D*P (j+1) k

theorem gap_split (h : Flags b P α) {j k : ℕ} (hj : j+k+1 < b) :
    gapOf K P α (j+1) k+gapOf K P α j (k+1) = gapOf K P α j k := by
  unfold gapOf
  rw [← h.split (j+1) k (by omega),← h.asplit j k hj]; ring

theorem meet_split (h : Flags b P α) (hd : d ≤ b) {j k : ℕ} (hj : j+k < d) :
    meet d K P α (j+1) k+meet d K P α j (k+1) = meet d K P α j k := by
  unfold meet
  have key : ((d:ℝ)-j-k-1)*(gapOf K P α (j+1) k+gapOf K P α j (k+1)) =
      ((d:ℝ)-j-k-1)*gapOf K P α j k := by
    rcases Nat.lt_or_ge (j+k+1) d with h1 | h1
    · rw [gap_split h (by omega)]
    · have : (d:ℝ) = j+k+1 := by exact_mod_cast (by omega : d = j+k+1)
      rw [this]; ring
  rcases j with _ | j
  · rw [Nat.zero_add] at key ⊢
    push_cast at key ⊢
    linear_combination key
  · have h2 := gap_split (K:=K) h (j:=j) (k:=k) (by omega)
    simp only [Nat.add_sub_cancel]
    push_cast at key ⊢
    linear_combination key+((j:ℝ)+1)*h2

theorem gap_nonneg (hM : Modest d K p D P α) {j k : ℕ} (hj : j+k+1 ≤ d) :
    0 ≤ gapOf K P α j k := by unfold gapOf; linarith [hM.sign j k hj]

theorem meet_nonneg (hM : Modest d K p D P α) {j k : ℕ} (hj : j+k ≤ d) :
    0 ≤ meet d K P α j k := by
  unfold meet
  refine add_nonneg ?_ ?_
  · rcases j with _ | j
    · simp
    · exact mul_nonneg (Nat.cast_nonneg _) (gap_nonneg hM (by simp; omega))
  · rcases hj.eq_or_lt with h | h
    · have : (d:ℝ) = j+k := by exact_mod_cast h.symm
      rw [this]; simp
    · refine mul_nonneg ?_ (gap_nonneg hM (by omega))
      have : ((j+k:ℕ):ℝ) ≤ d := Nat.cast_le.mpr hj
      push_cast at this; linarith

theorem growth_nonneg (hM : Modest d K p D P α) (hd : 0 < d) : 0 ≤ growth d K p D P α := by
  have h1 := hM.room
  have h2 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have h3 := hM.error
  have h4 := gap_nonneg hM (j:=0) (k:=0) (by omega)
  have h5 : 0 < K-d := by linarith
  have h6 : 0 < K := by linarith
  unfold growth; positivity

/-- The moment weights are flags of the same kind for d positions. -/
theorem moment_flags (h : Flags b P α) (hd : d ≤ b) (hd0 : 0 < d) (hM : Modest d K p D P α) :
    Flags d (fun j k => momentP d K p D P α j k/(1+growth d K p D P α))
      (fun j k => momentA K p D P α j k/(1+growth d K p D P α)) := by
  have hg := growth_nonneg hM hd0
  have hZ : 0 < 1+growth d K p D P α := by linarith
  have hr := hM.room
  have hdn : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have hK : 0 < K := by linarith
  have hKd : 0 < K-d := by linarith
  have hD := hM.error
  have hp : 0 < p := by linarith [hM.order]
  have hθ : (0:ℝ) ≤ d/(K-d) := by positivity
  refine ⟨?_,fun j k hj => ?_,fun j k hj => ?_,fun k hk => ?_,fun j k hj => ?_,fun j k hj => ?_⟩
  · have : momentP d K p D P α 0 0 = 1+growth d K p D P α := by
      unfold momentP growth meet
      rw [h.one]; push_cast; ring
    change momentP d K p D P α 0 0/_ = 1
    rw [this,div_self hZ.ne']
  · rw [← add_div]
    congr 1
    unfold momentP
    rw [← h.split j k (by omega),← meet_split h hd hj]; ring
  · rw [← add_div]
    congr 1
    unfold momentA
    rw [← h.split (j+1) k (by omega),← gap_split (K:=K) h (j:=j) (k:=k) (by omega)]; ring
  · refine div_nonneg (add_nonneg (h.zero k (by omega)) ?_) hZ.le
    have := meet_nonneg hM (j:=0) (k:=k) (by omega)
    positivity
  · refine div_nonneg (div_nonneg ?_ hK.le) hZ.le
    have h1 := gap_nonneg hM hj
    have h2 := hM.close j k hj
    have h3 := h.pos (j:=j+1) (k:=k) (by omega)
    have h4 : p*gapOf K P α j k ≤ P (j+1) k := by
      calc _ ≤ p*(D*P (j+1) k) := mul_le_mul_of_nonneg_left h2 hp.le
        _ = p*D*P (j+1) k := by ring
        _ ≤ 1*P (j+1) k := mul_le_mul_of_nonneg_right hM.small h3
        _ = _ := one_mul _
    have h5 : 0 ≤ p^2*D*gapOf K P α j k := by positivity
    linarith
  · rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hZ.le
    have h1 := gap_nonneg hM hj
    have h3 := h.pos (j:=j+1) (k:=k) (by omega)
    have hjd : (j:ℝ)+1 ≤ d := by exact_mod_cast (by omega : j+1 ≤ d)
    have h4 : ((j:ℝ)+1)*gapOf K P α j k ≤ meet d K P α (j+1) k := by
      unfold meet
      have h5 : 0 ≤ ((d:ℝ)-(j+1:ℕ)-k)*gapOf K P α (j+1) k := by
        rcases Nat.lt_or_ge (j+k+1) d with h6 | h6
        · refine mul_nonneg ?_ (gap_nonneg hM (by omega))
          have : ((j+1+k:ℕ):ℝ) ≤ d := Nat.cast_le.mpr (by omega)
          push_cast at this ⊢; linarith
        · have : (d:ℝ) = (j+1:ℕ)+k := by exact_mod_cast (by omega : d = j+1+k)
          rw [this]; simp
      rw [Nat.add_sub_cancel]
      push_cast at h5 ⊢; linarith
    have hj0 : (0:ℝ) ≤ (j:ℝ)+1 := by positivity
    have h6 : ((j:ℝ)+1)*P (j+1) k ≤ K*P (j+1) k := mul_le_mul_of_nonneg_right (by linarith) h3
    have h7 : 0 ≤ ((j:ℝ)+1)*(p*gapOf K P α j k) := by positivity
    have h8 : p^2*D*(((j:ℝ)+1)*gapOf K P α j k) ≤
        p^2*D*(1+d/(K-d))*meet d K P α (j+1) k := by
      have h9 : 0 ≤ meet d K P α (j+1) k := (by positivity : 0 ≤ ((j:ℝ)+1)*gapOf K P α j k).trans h4
      calc _ ≤ p^2*D*meet d K P α (j+1) k := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ h9
          exact le_mul_of_one_le_right (by positivity) (by linarith)
    unfold momentP momentA
    have h10 : (P (j+1) k+p^2*D*(1+d/(K-d))*meet d K P α (j+1) k/K)*K =
        K*P (j+1) k+p^2*D*(1+d/(K-d))*meet d K P α (j+1) k := by field_simp
    rw [← mul_div_assoc,div_le_iff₀ hK,h10]
    linarith

/-- A power is below its expansion to the second order. -/
theorem power_two {F x : ℝ} {n : ℕ} (hF : 0 < F) (hx : ((n:ℝ)+1)*|x| ≤ F) :
    (F+x)^(n+1) ≤ F^n*(F+((n:ℝ)+1)*x+((n:ℝ)+1)^2*(x^2/F)) := by
  have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
  set y := x/F with hy
  have hxy : x = F*y := by rw [hy]; field_simp
  have h1 : |((n:ℝ)+1)*y| ≤ 1 := by
    rw [abs_mul,abs_of_pos hn,hy,abs_div,abs_of_pos hF,← mul_div_assoc]
    exact (div_le_one hF).mpr hx
  have h2 := abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)
  have h3 : 0 ≤ 1+y := by
    have h4 := (abs_le.mp h1).1
    have h5 : (1:ℝ) ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
    by_contra h6
    nlinarith
  have h4 : (1+y)^(n+1) ≤ Real.exp (((n:ℝ)+1)*y) := by
    calc _ ≤ Real.exp y^(n+1) := pow_le_pow_left₀ h3 (by linarith [Real.add_one_le_exp y]) _
      _ = _ := by rw [← Real.exp_nat_mul]; push_cast; rfl
  have h5 : F+x = F*(1+y) := by rw [hxy]; ring
  rw [h5,mul_pow,pow_succ F n,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hF.le n)
  calc _ ≤ F*(1+((n:ℝ)+1)*y+(((n:ℝ)+1)*y)^2) := by
        refine mul_le_mul_of_nonneg_left (h4.trans (by linarith)) hF.le
    _ = _ := by rw [hxy]; field_simp

variable {A N : Finset (Fin L)} {a : Fin L}

/-- The expansion with a common denominator. -/
theorem power_over {B x R c : ℝ} {n : ℕ} (hB : 0 ≤ B) (hc : 0 < c) (hx : ((n:ℝ)+1)*|x| ≤ B)
    (hR : 0 ≤ R) (h : x^2 ≤ R*B) :
    ((B+x)/c)^(n+1) ≤ (B/c)^n*((B+((n:ℝ)+1)*x+((n:ℝ)+1)^2*R)/c) := by
  rcases hB.eq_or_lt with h0 | h0
  · have h1 : |x| = 0 := by
      rw [← h0] at hx
      have := abs_nonneg x
      have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
      nlinarith
    rw [abs_eq_zero.mp h1,← h0]
    simp only [add_zero,zero_div,mul_zero,ne_eq,Nat.add_one_ne_zero,not_false_eq_true,zero_pow]
    positivity
  · have h1 := (power_two h0 hx).trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left ((div_le_iff₀ h0).mpr h) (sq_nonneg ((n:ℝ)+1))) _)
        (pow_nonneg h0.le n))
    rw [div_pow,div_pow,div_mul_div_comm,← pow_succ]
    exact div_le_div_of_nonneg_right h1 (pow_pos hc _).le

/-- The moment of the ratio on the names seen in the block. -/
theorem favor_power (h : Flags b P α) (ha : a ∈ A) (hd : d ≤ b) (hd0 : 0 < d) {n : ℕ}
    (hM : Modest d A.card ((n:ℝ)+1) D P α) (hB : b ≤ Aᶜ.card) (hN : N.card ≤ d) :
    favorW b P α A a N^(n+1) ≤ flagW b P A N^n*((1+growth d A.card ((n:ℝ)+1) D P α)*
      favorW d (fun j k => momentP d A.card ((n:ℝ)+1) D P α j k/
          (1+growth d A.card ((n:ℝ)+1) D P α))
        (fun j k => momentA A.card ((n:ℝ)+1) D P α j k/(1+growth d A.card ((n:ℝ)+1) D P α)) A a N) := by
  have hg := growth_nonneg hM hd0
  have hZ : 0 < 1+growth d A.card ((n:ℝ)+1) D P α := by linarith
  set G := growth d A.card ((n:ℝ)+1) D P α
  have hr := hM.room
  have hdn : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have hKr : (0:ℝ) < A.card := by linarith
  have hK0 : 0 < A.card := Nat.cast_pos.mp hKr
  have hKd : (0:ℝ) < A.card-d := by linarith
  have hdK : 2*d < A.card := by exact_mod_cast hr
  have hK : (A.erase a).card = A.card-1 := card_erase_of_mem ha
  have hD := hM.error
  have hp := parts_card A N
  have hn1 : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hf : 0 < falling Aᶜ.card (N ∩ Aᶜ).card := falling_pos (by
    have := part_le N Aᶜ; omega)
  by_cases haN : a ∈ N
  · have hj := erase_part ha haN
    set j := (N ∩ A.erase a).card with hjd
    set k := (N ∩ Aᶜ).card with hkd
    have hgf : 0 < falling (A.card-1) j := falling_pos (by omega)
    set f := falling (A.card-1) j * falling Aᶜ.card k with hfd
    have hf0 : 0 < f := mul_pos hgf hf
    have e1 : flagW b P A N = P (j+1) k/(A.card*f) := by
      unfold flagW
      rw [if_pos (hN.trans hd),hj,falling_first hK0,← hkd,hfd,mul_assoc]
    have e2 : favorW b P α A a N = α j k/f := by
      unfold favorW
      rw [if_pos (hN.trans hd),if_pos haN,← hjd,← hkd,hK]
    have e3 : (1+G)*favorW d (fun j k => momentP d A.card ((n:ℝ)+1) D P α j k/(1+G))
        (fun j k => momentA A.card ((n:ℝ)+1) D P α j k/(1+G)) A a N =
        momentA A.card ((n:ℝ)+1) D P α j k/f := by
      unfold favorW
      rw [if_pos hN,if_pos haN,← hjd,← hkd,hK,← hfd]
      field_simp
    have hjk : j+k+1 ≤ d := by omega
    have g0 := gap_nonneg hM hjk
    have g1 := hM.close j k hjk
    have hP := h.pos (j:=j+1) (k:=k) (by omega)
    have e4 : α j k/f = (P (j+1) k+(-gapOf A.card P α j k))/(A.card*f) := by
      unfold gapOf; field_simp; ring
    have e5 : momentA A.card ((n:ℝ)+1) D P α j k/f = (P (j+1) k+((n:ℝ)+1)*(-gapOf A.card P α j k)+
        ((n:ℝ)+1)^2*(D*gapOf A.card P α j k))/(A.card*f) := by
      unfold momentA
      rw [div_div]; congr 1; ring
    rw [e1,e2,e3,e4,e5]
    refine power_over hP (by positivity) ?_ (by positivity) ?_
    · rw [abs_neg,abs_of_nonneg g0]
      calc _ ≤ ((n:ℝ)+1)*(D*P (j+1) k) := mul_le_mul_of_nonneg_left g1 hn1.le
        _ = ((n:ℝ)+1)*D*P (j+1) k := by ring
        _ ≤ 1*P (j+1) k := mul_le_mul_of_nonneg_right hM.small hP
        _ = _ := one_mul _
    · calc _ = gapOf A.card P α j k*gapOf A.card P α j k := by ring
        _ ≤ gapOf A.card P α j k*(D*P (j+1) k) := mul_le_mul_of_nonneg_left g1 g0
        _ = _ := by ring
  · have hj := congrArg card (erase_part' (A:=A) haN)
    set j := (N ∩ A.erase a).card with hjd
    set k := (N ∩ Aᶜ).card with hkd
    have hjA : j ≤ d := by omega
    have hgf : 0 < falling (A.card-1) j := falling_pos (by omega)
    set f := falling (A.card-1) j * falling Aᶜ.card k with hfd
    have hf0 : 0 < f := mul_pos hgf hf
    have hjK : (j:ℝ) ≤ d := Nat.cast_le.mpr hjA
    have hKj : (0:ℝ) < A.card-j := by linarith
    have hfall : falling A.card j*((A.card:ℝ)-j) = A.card*falling (A.card-1) j := by
      rw [← falling_first hK0,falling_succ,Nat.cast_sub (by omega)]
      first | done | ring
    have hfA : 0 < falling A.card j := falling_pos (by omega)
    have e1 : flagW b P A N = P j k*((A.card:ℝ)-j)/(A.card*f) := by
      unfold flagW
      rw [if_pos (hN.trans hd),← hj,← hkd,hfd,div_eq_div_iff (by positivity) (by positivity)]
      calc _ = P j k*(A.card*falling (A.card-1) j)*falling Aᶜ.card k := by ring
        _ = P j k*(falling A.card j*((A.card:ℝ)-j))*falling Aᶜ.card k := by rw [hfall]
        _ = _ := by ring
    have e2 : favorW b P α A a N = (P j k-j*α (j-1) k)/f := by
      unfold favorW
      rw [if_pos (hN.trans hd),if_neg haN,← hjd,← hkd,hK]
    have e3 : (1+G)*favorW d (fun j k => momentP d A.card ((n:ℝ)+1) D P α j k/(1+G))
        (fun j k => momentA A.card ((n:ℝ)+1) D P α j k/(1+G)) A a N =
        (momentP d A.card ((n:ℝ)+1) D P α j k-j*momentA A.card ((n:ℝ)+1) D P α (j-1) k)/f := by
      unfold favorW
      rw [if_pos hN,if_neg haN,← hjd,← hkd,hK,← hfd]
      field_simp
    have hP := h.pos (j:=j) (k:=k) (by omega)
    have hgap : 0 ≤ j*gapOf A.card P α (j-1) k ∧ j*gapOf A.card P α (j-1) k ≤ j*(D*P j k) ∧
        (j:ℝ)*(P (j-1+1) k) = j*P j k := by
      rcases hj0 : j with _ | i
      · simp
      · have g0 := gap_nonneg hM (j:=i) (k:=k) (by omega)
        have g1 := hM.close i k (by omega)
        rw [Nat.add_sub_cancel]
        exact ⟨by positivity,mul_le_mul_of_nonneg_left g1 (Nat.cast_nonneg _),rfl⟩
    obtain ⟨g0,g1,g2⟩ := hgap
    set Δ := gapOf A.card P α (j-1) k with hΔ
    have hα : (j:ℝ)*(A.card*α (j-1) k) = j*P j k-j*Δ := by
      rw [hΔ]; unfold gapOf; rw [← g2]; ring
    have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
    have hmeet : 0 ≤ ((d:ℝ)-j-k)*gapOf A.card P α j k := by
      rcases (show j+k ≤ d by omega).eq_or_lt with h6 | h6
      · have : (d:ℝ) = j+k := by exact_mod_cast h6.symm
        rw [this]; simp
      · refine mul_nonneg ?_ (gap_nonneg hM (by omega))
        have : ((j+k:ℕ):ℝ) ≤ d := Nat.cast_le.mpr h6.le
        push_cast at this; linarith
    have hθ : (0:ℝ) ≤ d/(A.card-d) := by positivity
    have e5 : P j k-j*α (j-1) k = (P j k*((A.card:ℝ)-j)+j*Δ)/A.card := by
      rw [eq_div_iff hKr.ne']; linear_combination -hα
    have e6 : momentP d A.card ((n:ℝ)+1) D P α j k-j*momentA A.card ((n:ℝ)+1) D P α (j-1) k =
        (P j k*((A.card:ℝ)-j)+((n:ℝ)+1)*(j*Δ)+((n:ℝ)+1)^2*(D*(d/(A.card-d)*(j*Δ)+
          (1+d/(A.card-d))*(((d:ℝ)-j-k)*gapOf A.card P α j k))))/A.card := by
      unfold momentP momentA meet
      rw [← hΔ,eq_div_iff hKr.ne']
      have h7 : (j:ℝ)*((P (j-1+1) k-((n:ℝ)+1)*Δ+((n:ℝ)+1)^2*D*Δ)/A.card)*A.card =
          j*P (j-1+1) k-((n:ℝ)+1)*(j*Δ)+((n:ℝ)+1)^2*D*(j*Δ) := by field_simp
      rw [sub_mul,h7,g2,add_mul,div_mul_cancel₀ _ hKr.ne']
      ring
    rw [e1,e2,e3,e5,e6,div_div,div_div]
    refine power_over (mul_nonneg hP hKj.le) (by positivity) ?_ (by positivity) ?_
    · rw [abs_of_nonneg g0]
      calc _ ≤ ((n:ℝ)+1)*(j*(D*P j k)) := mul_le_mul_of_nonneg_left g1 hn1.le
        _ = ((n:ℝ)+1)*D*(j*P j k) := by ring
        _ ≤ 1*(j*P j k) := mul_le_mul_of_nonneg_right hM.small (by positivity)
        _ = P j k*j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hP
    · have h8 : (j:ℝ) ≤ d/(A.card-d)*(A.card-j) := by
        rw [div_mul_eq_mul_div,le_div_iff₀ hKd]
        nlinarith
      have h9 : 0 ≤ D*((1+d/(A.card-d))*(((d:ℝ)-j-k)*gapOf A.card P α j k))*
          (P j k*((A.card:ℝ)-j)) := by positivity
      calc ((j:ℝ)*Δ)^2 = (j*Δ)*(j*Δ) := sq _
        _ ≤ (j*Δ)*(j*(D*P j k)) := mul_le_mul_of_nonneg_left g1 g0
        _ = (j*Δ)*(D*P j k)*j := by ring
        _ ≤ (j*Δ)*(D*P j k)*(d/(A.card-d)*(A.card-j)) :=
          mul_le_mul_of_nonneg_left h8 (by positivity)
        _ ≤ (j*Δ)*(D*P j k)*(d/(A.card-d)*(A.card-j))+
            D*((1+d/(A.card-d))*(((d:ℝ)-j-k)*gapOf A.card P α j k))*
              (P j k*((A.card:ℝ)-j)) := le_add_of_nonneg_right h9
        _ = _ := by ring

#print axioms JointRanks.Rare.moment_flags
#print axioms JointRanks.Rare.favor_power
end JointRanks.Rare
