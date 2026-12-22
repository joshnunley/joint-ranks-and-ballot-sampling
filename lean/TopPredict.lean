import Overlap

/-! Predictions from the tables of an electorate. The first bound holds for all order-d
tables. The second predicts separately for each favorite and uses one less order. -/
noncomputable section
namespace JointRanks.Predict
open Finset Real JointRanks.Reading JointRanks.Rare
variable {m n k d : ℕ}

/-- The first k names of each ballot. -/
def top (hk : k ≤ m) (P : Fin n → Ballot m) (v : Fin n) (i : Fin k) : Fin m := P v (i.castLE hk)

theorem top_injective (hk : k ≤ m) (P : Fin n → Ballot m) (v : Fin n) :
    Function.Injective (top hk P v) := (P v).injective.comp (Fin.castLE_injective hk)

/-- Lists without a repeated name. -/
def simple (k m : ℕ) : Finset (Fin k → Fin m) := by
  classical exact univ.filter Function.Injective

theorem top_simple (hk : k ≤ m) (P : Fin n → Ballot m) (v : Fin n) : top hk P v ∈ simple k m := by
  classical simpa [simple] using top_injective hk P v

theorem seen_tables (hk : k ≤ m) (hd : d ≤ m) {P Q : Fin n → Ballot m}
    (h : Agree (tableStats m d) P Q) {I : Finset (Fin k)} (hI : I.card ≤ d) (x : Fin k → Fin m) :
    seen (top hk P) I x = seen (top hk Q) I x := by
  classical
  have h1 := seen_same hd h (E:=I.image fun i => (i.castLE hk,x i))
    ((card_image_le.trans card_image_le).trans hI)
  have h2 (R : Fin n → Ballot m) :
      (univ.filter fun v => matches_ (I.image fun i => (i.castLE hk,x i)) (R v)).card =
        seen (top hk R) I x := by
    unfold seen
    refine congrArg card (Finset.ext fun v => ?_)
    rw [mem_filter,mem_filter]
    simp [top,matches_]
  rwa [h2,h2] at h1

theorem least_tables (hk : k ≤ m) (hd : d ≤ m) {P Q : Fin n → Ballot m}
    (h : Agree (tableStats m d) P Q) (x : Fin k → Fin m) :
    least (top hk P) d x = least (top hk Q) d x := by
  unfold least
  exact inf'_congr _ rfl fun I hI => seen_tables hk hd h (by simpa using hI) x

/-- The first bound: a prediction of the ordered first k names with overlap n^(-(k-d)/d). -/
theorem tables_predict (hn : 0 < n) (hd : 0 < d) (hdk : d ≤ k) (hk : k ≤ m) :
    ∃ Q : (Fin n → Ballot m) → (Fin k → Fin m) → ℝ, (∀ P, Law (Q P)) ∧
      (∀ P P', Agree (tableStats m d) P P' → Q P = Q P') ∧
      ∀ P, (n:ℝ)^(-(((k:ℝ)-d)/d)) ≤ overlap (Q P) (freq (top hk P)) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  refine ⟨fun P => guess (top hk P) d (simple k m),fun P => guess_law (top_simple hk P),
    fun P P' h => funext fun x => ?_,fun P => ?_⟩
  · unfold guess
    simp only [least_tables hk (hdk.trans hk) h]
  · have h := guess_overlap hd hdk (top_simple hk P)
    rwa [Fintype.card_fin] at h

section
variable [NeZero m]

/-- The voters with favorite a. -/
abbrev Fans (P : Fin n → Ballot m) (a : Fin m) := {v : Fin n // P v 0 = a}

/-- The names after the favorite. -/
def next (hk : k+1 ≤ m) (P : Fin n → Ballot m) (a : Fin m) (v : Fans P a) (i : Fin k) : Fin m :=
  top hk P v.1 i.succ

theorem fans_card (P : Fin n → Ballot m) (a : Fin m) : Fintype.card (Fans P a) = fans P a := by
  rw [Fintype.card_subtype]; rfl

theorem top_zero (hk : k+1 ≤ m) (P : Fin n → Ballot m) (v : Fin n) : top hk P v 0 = P v 0 := rfl

theorem next_seen (hk : k+1 ≤ m) (P : Fin n → Ballot m) (a : Fin m) (I : Finset (Fin k))
    (y : Fin k → Fin m) : seen (next hk P a) I y =
      seen (top hk P) (insert 0 (I.map (Fin.succEmb k))) (Fin.cons a y : Fin (k+1) → Fin m) := by
  classical
  unfold seen
  rw [← card_map (Function.Embedding.subtype fun v => P v 0 = a)]
  congr 1
  ext v
  rw [Finset.mem_map]
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨⟨u,hu⟩,h1,rfl⟩ i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hu
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact h1 j hj
  · intro h1
    exact ⟨⟨v,h1 0 (mem_insert_self _ _)⟩,
      fun i hi => h1 i.succ (mem_insert_of_mem (Finset.mem_map_of_mem _ hi)),rfl⟩

theorem next_exact (hk : k+1 ≤ m) (P : Fin n → Ballot m) (a : Fin m) (y : Fin k → Fin m) :
    exact (next hk P a) y = exact (top hk P) (Fin.cons a y : Fin (k+1) → Fin m) := by
  classical
  have h (V : Type) [Fintype V] (j : ℕ) (w : V → Fin j → Fin m) (x) : exact w x = seen w univ x := by
    unfold exact seen
    congr 1
    refine filter_congr fun v _ => ?_
    simp [funext_iff]
  rw [h,h,next_seen]
  congr 1
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The favorites with fewer than s voters. -/
def few (P : Fin n → Ballot m) (s : ℕ) (a : Fin m) : Prop := fans P a < s
instance (P : Fin n → Ballot m) (s : ℕ) (a : Fin m) : Decidable (few P s a) :=
  inferInstanceAs (Decidable (_ < _))

theorem exact_few (hk : k ≤ m) (h0 : 0 < k) (h1 : 1 ≤ d) (hd : d ≤ m) {P Q : Fin n → Ballot m}
    (h : Agree (tableStats m d) P Q) {x : Fin k → Fin m} (hx : fans P (x ⟨0,h0⟩) < 2^(d-1)) :
    exact (top hk P) x = exact (top hk Q) x := by
  classical
  have h2 (R : Fin n → Ballot m) : (exact (top hk R) x:ℤ) =
      ∑ G, if (∀ i, G (i.castLE hk) = x i) then (copies R G:ℤ) else 0 := by
    rw [copies_sum]
    unfold exact
    congr 2
    refine filter_congr fun v _ => ?_
    exact funext_iff
  have h3 : (exact (top hk P) x:ℤ) = exact (top hk Q) x := by
    rw [h2,h2]
    refine sum_congr rfl fun G _ => ?_
    split
    · rename_i hG
      rw [class_same h1 hd h]
      have h4 := hG ⟨0,h0⟩
      have h5 : G 0 = x ⟨0,h0⟩ := h4
      rw [h5]; exact hx
    · rfl
  exact_mod_cast h3

/-- The prediction that treats every favorite separately. -/
def split (hk : k+1 ≤ m) (d : ℕ) (P : Fin n → Ballot m) (x : Fin (k+1) → Fin m) : ℝ :=
  if few P (2^(d-1)) (x 0) then freq (top hk P) x else
    (fans P (x 0):ℝ)/n*guess (next hk P (x 0)) (d-1) (simple k m) (Fin.tail x)

theorem split_cons (hk : k+1 ≤ m) (d : ℕ) (P : Fin n → Ballot m) (a : Fin m) (y : Fin k → Fin m) :
    split hk d P (Fin.cons a y : Fin (k+1) → Fin m) = if few P (2^(d-1)) a then
      freq (top hk P) (Fin.cons a y : Fin (k+1) → Fin m) else
        (fans P a:ℝ)/n*guess (next hk P a) (d-1) (simple k m) y := rfl

theorem next_simple (hk : k+1 ≤ m) (P : Fin n → Ballot m) (a : Fin m) (v : Fans P a) :
    next hk P a v ∈ simple k m := by
  classical
  have h : Function.Injective (next hk P a v) :=
    (top_injective hk P v.1).comp (Fin.succ_injective k)
  simpa [simple] using h

omit [NeZero m] in
theorem word_sum (f : (Fin (k+1) → Fin m) → ℝ) :
    ∑ x, f x = ∑ a, ∑ y : Fin k → Fin m, f (Fin.cons a y : Fin (k+1) → Fin m) := by
  rw [← (Fin.consEquiv fun _ : Fin (k+1) => Fin m).sum_comp,Fintype.sum_prod_type]
  rfl

theorem class_freq (hk : k+1 ≤ m) (P : Fin n → Ballot m) (a : Fin m) (y : Fin k → Fin m) :
    freq (top hk P) (Fin.cons a y : Fin (k+1) → Fin m) = (fans P a:ℝ)/n*freq (next hk P a) y := by
  unfold freq
  rw [← next_exact,fans_card,Fintype.card_fin]
  rcases Nat.eq_zero_or_pos (fans P a) with h | h
  · have h1 : exact (next hk P a) y = 0 := by
      unfold exact
      rw [card_eq_zero,filter_eq_empty_iff]
      intro v
      have h2 := fans_card P a
      rw [h,Fintype.card_eq_zero_iff] at h2
      exact h2.elim v
    rw [h1,h]; simp
  · have : (0:ℝ) < fans P a := Nat.cast_pos.mpr h
    field_simp

theorem class_law (P : Fin n → Ballot m) (hk : k+1 ≤ m) {a : Fin m} (h : 0 < fans P a) :
    ∑ y, freq (next hk P a) y = 1 := by
  unfold freq
  rw [← sum_div,← Nat.cast_sum,exact_sum,div_self]
  rw [fans_card]; exact (Nat.cast_pos.mpr h).ne'

theorem split_part (hk : k+1 ≤ m) (P : Fin n → Ballot m) (a : Fin m) :
    ∑ y : Fin k → Fin m, split hk d P (Fin.cons a y : Fin (k+1) → Fin m) = (fans P a:ℝ)/n := by
  simp only [split_cons]
  split
  · simp only [class_freq]
    rw [← mul_sum]
    rcases Nat.eq_zero_or_pos (fans P a) with h | h
    · rw [h]; simp
    · rw [class_law P hk h,mul_one]
  · rename_i h
    have h1 : 0 < fans P a := lt_of_lt_of_le (by positivity) (not_lt.mp h)
    have : Nonempty (Fans P a) := by rw [← Fintype.card_pos_iff,fans_card]; exact h1
    rw [← mul_sum,(guess_law (next_simple hk P a)).2,mul_one]

theorem split_law (hn : 0 < n) (hk : k+1 ≤ m) (P : Fin n → Ballot m) : Law (split hk d P) := by
  classical
  refine ⟨fun x => ?_,?_⟩
  · unfold split
    split
    · unfold freq; positivity
    · rename_i h
      have h1 : 0 < fans P (x 0) := lt_of_lt_of_le (by positivity) (not_lt.mp h)
      have : Nonempty (Fans P (x 0)) := by rw [← Fintype.card_pos_iff,fans_card]; exact h1
      exact mul_nonneg (by positivity) ((guess_law (next_simple hk P (x 0))).1 _)
  · rw [word_sum]
    simp only [split_part]
    have h1 : ∑ a, fans P a = n := by
      unfold fans
      rw [← card_eq_sum_card_fiberwise (f:=fun v => P v 0) (s:=univ) (t:=univ) (by simp)]
      simp
    rw [← sum_div,← Nat.cast_sum,h1,div_self (Nat.cast_ne_zero.mpr hn.ne')]

theorem split_tables (hk : k+1 ≤ m) (h2 : 2 ≤ d) (hd : d ≤ m) {P Q : Fin n → Ballot m}
    (h : Agree (tableStats m d) P Q) : split hk d P = split hk d Q := by
  classical
  funext x
  have hf : fans P (x 0) = fans Q (x 0) := fans_same (by omega) hd h _
  unfold split
  by_cases h3 : few P (2^(d-1)) (x 0)
  · have h3' : few Q (2^(d-1)) (x 0) := by unfold few at h3 ⊢; rwa [← hf]
    rw [if_pos h3,if_pos h3']
    unfold freq
    rw [exact_few hk (Nat.succ_pos k) (by omega) hd h h3]
  · have h3' : ¬few Q (2^(d-1)) (x 0) := by unfold few at h3 ⊢; rwa [← hf]
    have h4 (y) : least (next hk P (x 0)) (d-1) y = least (next hk Q (x 0)) (d-1) y := by
      unfold least
      refine inf'_congr _ rfl fun I hI => ?_
      rw [next_seen,next_seen]
      refine seen_tables hk hd h ?_ _
      have h5 : I.card ≤ d-1 := by simpa using hI
      refine (card_insert_le _ _).trans ?_
      rw [card_map]; omega
    rw [if_neg h3,if_neg h3',hf]
    unfold guess
    simp only [h4]

/-- The bound with one less order, separately for each favorite. -/
theorem split_overlap (hk : k+1 ≤ m) (h2 : 2 ≤ d) (hdk : d ≤ k+1) (P : Fin n → Ballot m) :
    ∑ a, (fans P a:ℝ)/n*(if fans P a < 2^(d-1) then 1 else
      (fans P a:ℝ)^(-((((k+1:ℕ):ℝ)-d)/((d:ℝ)-1)))) ≤ overlap (split hk d P) (freq (top hk P)) := by
  classical
  unfold overlap
  rw [word_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [split_cons]
  unfold few
  by_cases h : fans P a < 2^(d-1)
  · simp only [if_pos h,min_self,class_freq]
    rw [← mul_sum]
    rcases Nat.eq_zero_or_pos (fans P a) with h | h
    · rw [h]; simp
    · rw [class_law P hk h]
  · have h1 : 0 < fans P a := lt_of_lt_of_le (by positivity) (not_lt.mp h)
    have : Nonempty (Fans P a) := by rw [← Fintype.card_pos_iff,fans_card]; exact h1
    have h3 := guess_overlap (w:=next hk P a) (d:=d-1) (by omega) (by omega) (next_simple hk P a)
    rw [fans_card] at h3
    have h4 : ((k:ℝ)-((d-1:ℕ):ℝ))/((d-1:ℕ):ℝ) = (((k+1:ℕ):ℝ)-d)/((d:ℝ)-1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring_nf
    rw [h4] at h3
    have h5 : 0 ≤ (fans P a:ℝ)/n := by positivity
    simp only [if_neg h,class_freq,← mul_min_of_nonneg _ _ h5]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left h3 h5

end

#print axioms JointRanks.Predict.tables_predict
#print axioms JointRanks.Predict.split_overlap
end JointRanks.Predict
