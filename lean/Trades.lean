import TableCost

/-! An integer array on rankings whose margins of order h all vanish is zero or has positive
mass at least 2^h. So the tables of order d determine all ballots with a given favorite when
there are fewer than 2^(d-1) of them. -/
noncomputable section
namespace JointRanks.Reading
open Finset Equiv JointRanks.Rare
variable {m d n h : ℕ}

/-- All sums over the rankings with at most h prescribed entries vanish. -/
def Void (h : ℕ) (f : Ballot m → ℤ) : Prop :=
  ∀ E : Entries (Fin m), E.card ≤ h → ∑ G, (if matches_ E G then f G else 0) = 0

theorem trade_mass {f : Ballot m → ℤ} (hf : Void h f) (h0 : f ≠ 0) : 2^h ≤ ∑ G, max (f G) 0 := by
  classical
  have hsum {h : ℕ} {f : Ballot m → ℤ} (hf : Void h f) : ∑ G, f G = 0 := by
    have := hf ∅ (by simp)
    simpa [matches_] using this
  induction h generalizing f with
  | zero =>
    rw [pow_zero]
    by_contra hc
    have h1 : ∑ G, max (f G) 0 = 0 := le_antisymm (by omega) (sum_nonneg fun _ _ => le_max_right _ _)
    have h2 (G) : f G ≤ 0 := by
      have := (sum_eq_zero_iff_of_nonneg fun G _ => le_max_right (f G) 0).mp h1 G (mem_univ G)
      exact max_eq_right_iff.mp this
    have h3 := (sum_eq_zero_iff_of_nonpos fun G _ => h2 G).mp (hsum hf)
    exact h0 (funext fun G => h3 G (mem_univ G))
  | succ h ih =>
    obtain ⟨G,hG⟩ := Function.ne_iff.mp h0
    obtain ⟨G',hG',hne⟩ : ∃ G', f G' ≠ 0 ∧ G' ≠ G := by
      by_contra hc
      push Not at hc
      have h1 := hsum hf
      rw [sum_eq_single G (fun G' _ h2 => by_contra fun h3 => h2 (hc G' h3)) (by simp)] at h1
      exact hG h1
    obtain ⟨i,hi⟩ : ∃ i, G' i ≠ G i := by
      by_contra hc
      push Not at hc
      exact hne (Equiv.ext hc)
    let g (c : Fin m) : Ballot m → ℤ := fun H => if H i = c then f H else 0
    have hg (c) : Void h (g c) := by
      intro E hE
      have h1 := hf (insert (i,c) E) ((card_insert_le _ _).trans (by omega))
      refine Eq.trans (sum_congr rfl fun H _ => ?_) h1
      have h2 : matches_ (insert (i,c) E) H ↔ H i = c ∧ matches_ E H := by simp [matches_]
      simp only [g,h2]
      by_cases h3 : H i = c <;> by_cases h4 : matches_ E H <;> simp [h3,h4]
    have hn {H : Ballot m} (hH : f H ≠ 0) : g (H i) ≠ 0 := by
      refine Function.ne_iff.mpr ⟨H,?_⟩
      simpa [g] using hH
    have h1 := ih (hg _) (hn hG)
    have h2 := ih (hg _) (hn hG')
    rw [pow_succ]
    have h3 : ∑ H, max (g (G i) H) 0+∑ H, max (g (G' i) H) 0 ≤ ∑ H, max (f H) 0 := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun H _ => ?_
      simp only [g]
      by_cases h4 : H i = G i
      · have h5 : H i ≠ G' i := fun h => hi (h.symm.trans h4)
        rw [if_pos h4,if_neg h5]; simp
      · rw [if_neg h4]
        split <;> simp
    linarith

/-- The number of ballots equal to G. -/
def copies (P : Fin n → Ballot m) (G : Ballot m) : ℕ := (univ.filter fun v => P v = G).card

theorem copies_sum (P : Fin n → Ballot m) (p : Ballot m → Prop) [DecidablePred p] :
    ∑ G, (if p G then (copies P G:ℤ) else 0) = (univ.filter fun v => p (P v)).card := by
  classical
  unfold copies
  simp only [card_filter,Nat.cast_sum]
  have (G : Ballot m) : (if p G then ∑ v, ((if P v = G then 1 else 0 : ℕ):ℤ) else 0) =
      ∑ v, if P v = G then (if p G then (1:ℤ) else 0) else 0 := by
    split
    · exact sum_congr rfl fun v _ => by split <;> simp
    · simp
  simp only [this]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq univ (P v) fun G => if p G then (1:ℤ) else 0]
  simp

variable [NeZero m]

/-- The voters whose first choice is c. -/
def fans (P : Fin n → Ballot m) (c : Fin m) : ℕ := (univ.filter fun v => P v 0 = c).card

theorem fans_same (h1 : 1 ≤ d) (hd : d ≤ m) {P Q : Fin n → Ballot m}
    (h : Agree (tableStats m d) P Q) (c : Fin m) : fans P c = fans Q c := by
  have h2 := seen_same hd h (E:={(0,c)}) (by simpa [places] using h1)
  simpa [fans,matches_] using h2

/-- A small class of ballots is determined by the tables. -/
theorem class_same (h1 : 1 ≤ d) (hd : d ≤ m) {P Q : Fin n → Ballot m}
    (h : Agree (tableStats m d) P Q) {G : Ballot m} (hc : fans P (G 0) < 2^(d-1)) :
    copies P G = copies Q G := by
  classical
  let f : Ballot m → ℤ := fun H => if H 0 = G 0 then (copies P H:ℤ)-copies Q H else 0
  have hf : Void (d-1) f := by
    intro E hE
    have h2 := seen_same hd h (E:=insert (0,G 0) E)
      (card_image_le.trans ((card_insert_le _ _).trans (by omega)))
    have h3 (R : Fin n → Ballot m) := copies_sum R fun H => matches_ (insert (0,G 0) E) H
    have h4 : ∑ H, (if matches_ E H then f H else 0) =
        ∑ H, (if matches_ (insert (0,G 0) E) H then (copies P H:ℤ) else 0)-
          ∑ H, (if matches_ (insert (0,G 0) E) H then (copies Q H:ℤ) else 0) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun H _ => ?_
      have h5 : matches_ (insert (0,G 0) E) H ↔ H 0 = G 0 ∧ matches_ E H := by simp [matches_]
      simp only [f,h5]
      by_cases h6 : H 0 = G 0 <;> by_cases h7 : matches_ E H <;> simp [h6,h7]
    rw [h4,h3,h3,h2,sub_self]
  have h5 : f = 0 := by
    by_contra h0
    have h2 := trade_mass hf h0
    have h3 : ∑ H, max (f H) 0 ≤ ∑ H, if H 0 = G 0 then (copies P H:ℤ) else 0 := by
      refine sum_le_sum fun H _ => ?_
      simp only [f]
      split
      · exact max_le (by linarith [Int.natCast_nonneg (copies Q H)]) (Int.natCast_nonneg _)
      · simp
    have h4 := copies_sum P fun H => H 0 = G 0
    rw [h4] at h3
    have h6 : ((2:ℤ)^(d-1)) ≤ fans P (G 0) := h2.trans h3
    have h7 : 2^(d-1) ≤ fans P (G 0) := by exact_mod_cast h6
    omega
  have h6 := congrFun h5 G
  simp only [f,if_true,Pi.zero_apply] at h6
  omega

/-- Equal fibers give a permutation. -/
theorem align {X : Type} [DecidableEq X] {f g : Fin n → X}
    (h : ∀ x, (univ.filter fun v => f v = x).card = (univ.filter fun v => g v = x).card) :
    ∃ σ : Perm (Fin n), ∀ v, g (σ v) = f v := by
  have e (x : X) : {v // f v = x} ≃ {v // g v = x} := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_subtype,Fintype.card_subtype]
    exact h x
  refine ⟨(sigmaFiberEquiv f).symm.trans ((sigmaCongrRight e).trans (sigmaFiberEquiv g)),
    fun v => ?_⟩
  change g ((e (f v) ⟨v,rfl⟩).val) = f v
  exact (e (f v) ⟨v,rfl⟩).property

/-- The voters outside the large classes can be matched with equal ballots. -/
theorem small_align (h1 : 1 ≤ d) (hd : d ≤ m) {P Q : Fin n → Ballot m}
    (h : Agree (tableStats m d) P Q) : ∃ σ : Perm (Fin n), ∀ v,
      (fans P (P v 0) < 2^(d-1) → Q (σ v) = P v) ∧
      (2^(d-1) ≤ fans P (P v 0) → 2^(d-1) ≤ fans P (Q (σ v) 0)) := by
  classical
  let lab (R : Fin n → Ballot m) (v : Fin n) : Option (Ballot m) :=
    if fans P (R v 0) < 2^(d-1) then some (R v) else none
  have hsome (R : Fin n → Ballot m) (G : Ballot m) : (univ.filter fun v => lab R v = some G).card =
      if fans P (G 0) < 2^(d-1) then copies R G else 0 := by
    split
    · rename_i h2
      unfold copies
      congr 1
      refine filter_congr fun v _ => ?_
      simp only [lab]
      constructor
      · intro h3
        split at h3
        · exact Option.some.inj h3
        · cases h3
      · rintro rfl; rw [if_pos h2]
    · rename_i h2
      rw [card_eq_zero,filter_eq_empty_iff]
      intro v _ h3
      simp only [lab] at h3
      split at h3
      · rename_i h4; rw [Option.some.inj h3] at h4; exact h2 h4
      · cases h3
  have hall (R : Fin n → Ballot m) : (univ.filter fun v => lab R v = none).card+
      ∑ G, (univ.filter fun v => lab R v = some G).card = n := by
    rw [← Fintype.sum_option (fun x => (univ.filter fun v => lab R v = x).card)]
    rw [← card_eq_sum_card_fiberwise (f:=lab R) (s:=univ) (t:=univ) (by simp)]
    simp
  have heq (G) : (univ.filter fun v => lab P v = some G).card =
      (univ.filter fun v => lab Q v = some G).card := by
    rw [hsome,hsome]
    split
    · rename_i h2; exact class_same h1 hd h h2
    · rfl
  obtain ⟨σ,hσ⟩ := align (f:=lab P) (g:=lab Q) (by
    rintro (_ | G)
    · have a1 := hall P
      have a2 := hall Q
      simp only [heq] at a1
      omega
    · exact heq G)
  refine ⟨σ,fun v => ⟨fun h2 => ?_,fun h2 => ?_⟩⟩
  · have h3 := hσ v
    simp only [lab,if_pos h2] at h3
    split at h3
    · exact Option.some.inj h3
    · cases h3
  · have h3 := hσ v
    simp only [lab,if_neg (not_lt.mpr h2)] at h3
    split at h3
    · cases h3
    · rename_i h4; exact not_lt.mp h4

/-- The large classes are few. -/
theorem large_few (P : Fin n → Ballot m) (s : ℕ) (hs : 0 < s) :
    (univ.filter fun c => s ≤ fans P c).card ≤ n/s := by
  classical
  rw [Nat.le_div_iff_mul_le hs]
  have h1 : ∑ c, fans P c = n := by
    unfold fans
    rw [← card_eq_sum_card_fiberwise (f:=fun v => P v 0) (s:=univ) (t:=univ) (by simp)]
    simp
  calc _ ≤ ∑ c ∈ univ.filter fun c => s ≤ fans P c, fans P c := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun c hc => (mem_filter.mp hc).2
    _ ≤ ∑ c, fans P c := sum_le_sum_of_subset (filter_subset _ _)
    _ = n := h1

omit [NeZero m] in
/-- Tables of order m determine every ballot. -/
theorem full_align {P Q : Fin n → Ballot m} (h : Agree (tableStats m m) P Q) :
    ∃ σ : Perm (Fin n), ∀ v, Q (σ v) = P v := by
  classical
  refine align fun G => ?_
  have h2 := seen_same le_rfl h (E:=univ.image fun i => (i,G i))
    ((card_le_univ _).trans (by simp))
  have h3 (H : Ballot m) : matches_ (univ.image fun i => (i,G i)) H ↔ H = G := by
    simp only [matches_,mem_image,mem_univ,true_and,forall_exists_index,forall_apply_eq_imp_iff]
    exact ⟨fun h => Equiv.ext h,fun h i => by rw [h]⟩
  simpa only [h3] using h2

#print axioms JointRanks.Reading.trade_mass
#print axioms JointRanks.Reading.small_align
#print axioms JointRanks.Reading.full_align
end JointRanks.Reading
