import ThinBlocks

/-! Covers of long ranges of ranks by doubling blocks. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {T m : ℕ} {limit : Asked T m → Prop}

/-- Consecutive doubling blocks. -/
theorem doubling_cover {h q : ℕ} {M : ℕ → ℝ}
    (hb : ∀ j < q, Covered T m limit (M j) (ranksIn m (2^j*h) (2*(2^j*h)))) :
    Covered T m limit (∑ j ∈ range q, M j) (ranksIn m h (2^q*h)) := by
  classical
  refine Covered.sum (range q) (U:=ranksIn m h (2^q*h)) (fun j hj => hb j (mem_range.mp hj))
    fun r hr => ?_
  obtain ⟨h1,h2⟩ := (mem_filter.mp hr).2
  have : ∃ j, r.val < 2^(j+1)*h := ⟨q,h2.trans_le (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ q)))⟩
  have hf := Nat.find_spec this
  refine ⟨Nat.find this,?_,?_⟩
  · rw [mem_range]
    by_contra hge
    push Not at hge
    rcases Nat.eq_zero_or_pos q with hq0 | hq0
    · subst hq0; simp at h2; omega
    · refine Nat.find_min this (m:=q-1) (by omega) ?_
      rwa [Nat.sub_add_cancel hq0]
  · simp only [ranksIn,mem_filter,mem_univ,true_and]
    refine ⟨?_,by rw [← mul_assoc,← pow_succ']; exact hf⟩
    rcases Nat.eq_zero_or_pos (Nat.find this) with h0 | h0
    · rw [h0]; simpa using h1
    · have := Nat.find_min this (m:=Nat.find this-1) (by omega)
      rw [Nat.sub_add_cancel h0] at this
      exact not_lt.mp this

theorem empty_cover {M : ℝ} (hM : 0 ≤ M) {I : Finset (Fin m)} (hI : ∀ r, r ∉ I) :
    Covered T m limit M I :=
  ⟨Empty,inferInstance,fun _ => 0,fun e => e.elim,fun e => e.elim,fun e => e.elim,by simpa using hM,
    fun n _ P u _ a => by simp [part,hI]⟩

/-- Doubling blocks from h on, one of which is chosen at random. -/
theorem deep_cover (hm : 4 ≤ m) (h00 : limit fun _ => ∅) {h q : ℕ}
    (hq : ∀ j < q, (2:ℝ)^j*h ≤ √m) {u : ℕ} (h0 : 0 < u) (hu : u ≤ h) {j₀ : Fin T}
    (h1 : ∀ r : Fin m, limit fun i => if i = j₀ then {r} else ∅)
    {J : Finset (Fin T)} (hj : j₀ ∉ J) (hJ : 0 < J.card) (hR : ∀ I, allows limit I u j₀ J)
    {A E : ℝ} (hA : (q:ℝ) ≤ A) (hE : 0 < E) (hcap : J.card * u * E ≤ A*m)
    (hdeep : 4*A^2*u*m ≤ h*E^2) :
    Covered T m limit (3*E + 4*A^2*m^2/(J.card*u^2*E^2)) (ranksIn m h (2^q*h)) := by
  have hm0 : 0 < m := by omega
  have hs2 : 2 ≤ √(m:ℝ) := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by exact_mod_cast hm)
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt (Nat.cast_nonneg _)
  rcases Nat.eq_zero_or_pos q with hq0 | hq0
  · subst hq0
    refine empty_cover (by positivity) fun r hr => ?_
    have := (mem_filter.mp hr).2
    simp at this
    omega
  let _ : Nonempty (Fin q) := ⟨⟨0,hq0⟩⟩
  have hle (j : Fin q) : 2*(2^j.val*h) ≤ m := by
    have h2 := hq j.val j.isLt
    have : 2*((2:ℝ)^j.val*h) ≤ m := by
      rw [← hss]; exact mul_le_mul hs2 h2 (by positivity) (by positivity)
    exact_mod_cast this
  have hge (j : Fin q) : h ≤ 2^j.val*h := Nat.le_mul_of_pos_left _ (by positivity)
  refine thin_blocks hm0 h00 (B:=Fin q) (I:=fun j => ranksIn m (2^j.val*h) (2*(2^j.val*h)))
    (k:=fun j => 2^j.val*h) (fun j r hr => (mem_filter.mp hr).2.1)
    (fun j => by rw [ranksIn_card (hle j)]; omega) ?_ h0 (fun j => hu.trans (hge j)) h1 hj hJ
    (fun j => hR _) (by rwa [Fintype.card_fin]) hE hcap (fun j => ?_) (fun r hr => ?_)
  · have key {i j : Fin q} (hij : i.val < j.val) :
        Disjoint (ranksIn m (2^i.val*h) (2*(2^i.val*h))) (ranksIn m (2^j.val*h) (2*(2^j.val*h))) := by
      refine disjoint_left.mpr fun r hr hr' => ?_
      have a1 := (mem_filter.mp hr).2.2
      have a2 := (mem_filter.mp hr').2.1
      have a3 : 2*(2^i.val*h) ≤ 2^j.val*h := by
        rw [← mul_assoc,← pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hij)
      omega
    intro i j hij
    rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e)) with e | e
    · exact key e
    · exact (key e).symm
  · refine hdeep.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact_mod_cast hge j
  · obtain ⟨h1,h2⟩ := (mem_filter.mp hr).2
    have : ∃ j, r.val < 2^(j+1)*h := ⟨q,h2.trans_le (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ q)))⟩
    classical
    have hf := Nat.find_spec this
    have hlt : Nat.find this < q := by
      by_contra hge
      push Not at hge
      refine Nat.find_min this (m:=q-1) (by omega) ?_
      rwa [Nat.sub_add_cancel hq0]
    refine ⟨⟨Nat.find this,hlt⟩,?_⟩
    simp only [ranksIn,mem_filter,mem_univ,true_and]
    refine ⟨?_,by rw [← mul_assoc,← pow_succ']; exact hf⟩
    rcases Nat.eq_zero_or_pos (Nat.find this) with h0 | h0
    · rw [h0]; simpa using h1
    · have := Nat.find_min this (m:=Nat.find this-1) (by omega)
      rw [Nat.sub_add_cancel h0] at this
      exact not_lt.mp this

/-- Harmonic mass of s doublings. -/
theorem harmonic_doublings {a : ℕ} (ha : 0 < a) (s : ℕ) :
    ∑ i ∈ Ico a (2^s*a), 1/((i:ℝ)+1) ≤ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have e1 : a ≤ 2^s*a := Nat.le_mul_of_pos_left _ (by positivity)
    have e2 : 2^s*a ≤ 2^(s+1)*a := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
    rw [← sum_Ico_consecutive _ e1 e2]
    push_cast
    refine add_le_add ih ?_
    have h0 : (0:ℝ) < ((2^s*a:ℕ):ℝ) := Nat.cast_pos.mpr (by positivity)
    refine (sum_le_card_nsmul _ _ (1/((2^s*a:ℕ):ℝ)) fun i hi => ?_).trans ?_
    · refine one_div_le_one_div_of_le h0 ?_
      have : ((2^s*a:ℕ):ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      linarith
    · have e3 : 2^(s+1)*a = 2^s*a+2^s*a := by rw [pow_succ]; ring
      rw [Nat.card_Ico,nsmul_eq_mul,e3,Nat.add_sub_cancel]
      exact le_of_eq (mul_one_div_cancel h0.ne')

#print axioms JointRanks.Reading.deep_cover
#print axioms JointRanks.Reading.doubling_cover
end JointRanks.Reading
