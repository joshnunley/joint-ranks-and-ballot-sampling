import Templates
import RuleDual
import Trades

/-! The bound from finite lists: D(n) ≤ n·𝓗(m/n²) + ⌊n/2^(d-1)⌋. The tables determine all
ballots of a favorite with fewer than 2^(d-1) voters. The other favorites get mass one each. -/
noncomputable section
namespace JointRanks.Templates
open Finset Equiv JointRanks.Reading JointRanks.Rankings
variable {m n d : ℕ}

theorem scaled_own {B : Ballot m} {z : ℝ} {w : Fin m → ℝ} (h : Scaled B z w) (i : Fin m) :
    ((i.val:ℝ)+1)*w (B i) ≤ z := by
  rw [← h.sum,← Equiv.sum_comp B]
  calc _ = ∑ _j ∈ Iic i, w (B i) := by
        rw [sum_const,Fin.card_Iic,nsmul_eq_mul]; push_cast; ring
    _ ≤ ∑ j ∈ Iic i, w (B j) := sum_le_sum fun j hj => h.anti j i (mem_Iic.mp hj)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h.low _

section
variable [NeZero m] {Θ : Type} [Fintype Θ]

theorem family_bound (hn : 0 < n) {P : Θ → Fin n → Ballot m} (R : Fin n → Ballot m)
    (σ : Θ → Perm (Fin n)) (big : Finset (Fin m))
    (h : ∀ θ v, (R v 0 ∉ big → P θ (σ θ v) = R v) ∧ (R v 0 ∈ big → P θ (σ θ v) 0 ∈ big))
    {z : Θ → Fin m → ℝ} {w : Θ → Fin m → Fin n → Fin m → ℝ} (hw : Charges P z w)
    (hc : ∀ c, column w c ≤ 1) : own w ≤ n*share (m/(n:ℝ)^2)+big.card := by
  classical
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hw0 (θ b v c) : 0 ≤ w θ b v c := (hw θ b v).low c
  have hcol (c) : column w c = ∑ v, ∑ θ, ∑ b, w θ b (σ θ v) c := by
    unfold column
    rw [sum_comm (s:=(univ : Finset (Fin n)))]
    refine sum_congr rfl fun θ _ => ?_
    rw [sum_comm (s:=(univ : Finset (Fin n)))]
    exact sum_congr rfl fun b _ => (Equiv.sum_comp (σ θ) fun v => w θ b v c).symm
  have hown : own w = ∑ v, ∑ θ, ∑ b, w θ b (σ θ v) b := by
    unfold own
    rw [sum_comm (s:=(univ : Finset (Fin n)))]
    refine sum_congr rfl fun θ _ => ?_
    rw [sum_comm (s:=(univ : Finset (Fin n)))]
    exact sum_congr rfl fun b _ => (Equiv.sum_comp (σ θ) fun v => w θ b v b).symm
  let s (v : Fin n) (i : Fin m) : ℝ :=
    if R v 0 ∈ big then 0 else ∑ θ, ((i.val:ℝ)+1)*w θ (R v i) (σ θ v) (R v i)
  have hs (v) (i : Fin m) (hv : R v 0 ∉ big) :
      s v i/((i.val:ℝ)+1) = ∑ θ, w θ (R v i) (σ θ v) (R v i) := by
    simp only [s,if_neg hv]
    rw [← mul_sum,mul_div_cancel_left₀ _ (by positivity)]
  have hzero (v) (hv : R v 0 ∈ big) : s v = fun _ => 0 := funext fun i => by simp only [s,if_pos hv]
  have hfit : Fits (m/(n:ℝ)^2) R (fun a => ∑ θ, z θ a) s := by
    refine ⟨fun v i => ?_,fun v i => ?_,fun a => ?_,fun a => ?_,?_⟩
    · simp only [s]
      split
      · exact le_rfl
      · exact sum_nonneg fun θ _ => mul_nonneg (by positivity) (hw0 _ _ _ _)
    · simp only [s]
      split
      · exact sum_nonneg fun θ _ => (hw θ _ (σ θ v)).nonneg
      · rename_i hv
        refine sum_le_sum fun θ _ => ?_
        have h1 := hw θ (R v i) (σ θ v)
        rw [(h θ v).1 hv] at h1
        exact scaled_own h1 i
    · exact sum_nonneg fun θ _ => (hw θ a ⟨0,hn⟩).nonneg
    · refine le_trans ?_ (hc a)
      rw [hcol]
      refine sum_le_sum fun v _ => ?_
      by_cases hv : R v 0 ∈ big
      · rw [hzero v hv]
        simp only [later,zero_div,ite_self,sum_const_zero]
        exact sum_nonneg fun θ _ => sum_nonneg fun b _ => hw0 _ _ _ _
      · unfold later
        simp only [hs v _ hv]
        rw [sum_comm (s:=(univ : Finset Θ)),← Equiv.sum_comp (R v) fun b => ∑ θ, w θ b (σ θ v) a]
        refine sum_le_sum fun i _ => ?_
        split
        · rename_i hi
          refine sum_le_sum fun θ _ => ?_
          have h1 := hw θ (R v i) (σ θ v)
          rw [(h θ v).1 hv] at h1
          have h2 := h1.anti _ _ hi
          rwa [Equiv.apply_symm_apply] at h2
        · exact sum_nonneg fun θ _ => hw0 _ _ _ _
    · have h1 : (n:ℝ)*∑ a, ∑ θ, z θ a = ∑ c, column w c := by
        unfold column
        rw [sum_comm (s:=(univ : Finset (Fin m))) (t:=(univ : Finset Θ))]
        rw [sum_comm (s:=(univ : Finset (Fin m))) (t:=(univ : Finset Θ)),mul_sum]
        refine sum_congr rfl fun θ _ => ?_
        rw [sum_comm,mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
        simp only [(hw θ a _).sum]
        simp
      have h2 : ∑ c, column w c ≤ m := (sum_le_sum fun c _ => hc c).trans (by simp)
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith
  have hmain := hfit.le_share hn
  rw [div_le_iff₀' hn'] at hmain
  have hsplit : own w ≤ ∑ v, Rankings.gain (s v)+∑ v, ∑ c ∈ big, ∑ θ, ∑ b, w θ b (σ θ v) c := by
    rw [hown,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    by_cases hv : R v 0 ∈ big
    · rw [hzero v hv]
      simp only [Rankings.gain,zero_div,sum_const_zero,zero_add]
      rw [sum_comm (s:=big)]
      refine sum_le_sum fun θ _ => ?_
      rw [sum_comm (s:=big)]
      refine sum_le_sum fun b _ => ?_
      refine le_trans ?_ (single_le_sum (f:=fun c => w θ b (σ θ v) c)
        (fun c _ => hw0 θ b (σ θ v) c) ((h θ v).2 hv))
      have h1 := (hw θ b (σ θ v)).anti 0 ((P θ (σ θ v)).symm b) (Fin.zero_le _)
      rwa [Equiv.apply_symm_apply] at h1
    · refine le_add_of_le_of_nonneg (le_of_eq ?_)
        (sum_nonneg fun c _ => sum_nonneg fun θ _ => sum_nonneg fun b _ => hw0 _ _ _ _)
      unfold Rankings.gain
      simp only [hs v _ hv]
      rw [sum_comm (s:=(univ : Finset (Fin m)))]
      exact sum_congr rfl fun θ _ => (Equiv.sum_comp (R v) fun b => w θ b (σ θ v) b).symm
  have hbig : ∑ v, ∑ c ∈ big, ∑ θ, ∑ b, w θ b (σ θ v) c ≤ big.card := by
    rw [sum_comm]
    simp only [← hcol]
    refine (sum_le_sum fun c _ => hc c).trans (by simp)
  linarith

end

theorem agree_refl (K : Set (Ballot m → ℤ)) (P : Fin n → Ballot m) : Agree K P P := fun _ _ => rfl

open scoped Classical in
/-- It is enough to serve each class of electorates with equal data. -/
theorem sized_rule (hm : 0 < m) {K : Set (Ballot m → ℤ)} {F : ℝ} (hF : 0 ≤ F)
    (h : ∀ (P₀ : Fin n → Ballot m) z w, Charges (fun Q : {Q // Agree K P₀ Q} => Q.1) z w →
      (∀ c, column w c ≤ 1) → own w ≤ F) : F ∈ sizedFactors K n := by
  have hq (P₀ : Fin n → Ballot m) : ∃ q : Fin m → ℝ, Reading.lottery q ∧ ∀ Q, Agree K P₀ Q →
      ∀ u : Fin n → Fin m → ℝ, (∀ v, agrees (Q v) (u v)) →
        ∀ a, ∑ v, u v a ≤ F*∑ c, q c*∑ v, u v c := by
    have : Nonempty {Q // Agree K P₀ Q} := ⟨⟨P₀,agree_refl K P₀⟩⟩
    obtain ⟨q,h1,h2⟩ := rule_exists hm hF (h P₀)
    exact ⟨q,h1,fun Q hQ => h2 ⟨Q,hQ⟩⟩
  choose q hq1 hq2 using hq
  let S : Setoid (Fin n → Ballot m) := ⟨Agree K,agree_refl K,fun h κ hκ => (h κ hκ).symm,
    fun h h' κ hκ => (h κ hκ).trans (h' κ hκ)⟩
  refine ⟨hF,fun P => q (Quotient.out (Quotient.mk S P)),fun P => hq1 _,fun P Q hPQ => ?_,
    fun P u hu a => ?_⟩
  · have : Quotient.mk S P = Quotient.mk S Q := Quotient.sound hPQ
    simp only [this]
  · have h1 := hq2 _ P (Quotient.mk_out (s:=S) P) u hu a
    simp only [welfare,mul_div_assoc']
    rw [← sum_div,mul_div_assoc']
    exact div_le_div_of_nonneg_right h1 (Nat.cast_nonneg n)

theorem share_arg (m n : ℕ) : 0 ≤ (m:ℝ)/(n:ℝ)^2 := by positivity

/-- The bound for tables of order d and exactly n voters. -/
theorem sized_upper (hn : 0 < n) (h1 : 1 ≤ d) (hd : d ≤ m) :
    sizedCost (tableStats m d) n ≤ n*share (m/(n:ℝ)^2)+(n/2^(d-1) : ℕ) := by
  classical
  have hm : 0 < m := by omega
  have : NeZero m := ⟨hm.ne'⟩
  refine csInf_le (sized_below _ _) (sized_rule hm
    (add_nonneg (mul_nonneg (Nat.cast_nonneg n) (share_nonneg (share_arg m n))) (Nat.cast_nonneg _))
    fun P₀ z w hw hc => ?_)
  choose σ hσ using fun Q : {Q // Agree (tableStats m d) P₀ Q} => small_align h1 hd Q.2
  refine (family_bound hn P₀ σ (univ.filter fun c => 2^(d-1) ≤ fans P₀ c) (fun Q v => ⟨fun h => ?_,
    fun h => ?_⟩) hw hc).trans (add_le_add le_rfl (Nat.cast_le.mpr (large_few P₀ _ (by positivity))))
  · refine (hσ Q v).1 ?_
    simpa using h
  · rw [mem_filter] at h ⊢
    exact ⟨mem_univ _,(hσ Q v).2 h.2⟩

/-- Every factor from the bound for lists on is attained with complete rankings. -/
theorem full_member (hn : 0 < n) (hm : 0 < m) {F : ℝ} (hF : n*share (m/(n:ℝ)^2) ≤ F) :
    F ∈ sizedFactors (tableStats m m) n := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  refine sized_rule hm ((mul_nonneg (Nat.cast_nonneg n) (share_nonneg (share_arg m n))).trans hF)
    fun P₀ z w hw hc => ?_
  choose σ hσ using fun Q : {Q // Agree (tableStats m m) P₀ Q} => full_align Q.2
  have h := family_bound hn P₀ σ ∅ (fun Q v => ⟨fun _ => hσ Q v,fun h => by simp at h⟩) hw hc
  rw [card_empty,Nat.cast_zero,add_zero] at h
  exact h.trans hF

/-- For complete rankings the last term can be removed. -/
theorem sized_upper_full (hn : 0 < n) (hm : 0 < m) :
    sizedCost (tableStats m m) n ≤ n*share (m/(n:ℝ)^2) :=
  csInf_le (sized_below _ _) (full_member hn hm le_rfl)

#print axioms JointRanks.Templates.sized_upper
#print axioms JointRanks.Templates.sized_upper_full
end JointRanks.Templates
