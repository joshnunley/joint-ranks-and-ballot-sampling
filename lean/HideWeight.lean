import DiluteLaw

/-! Weights of the names in a block. Every position of the block is flagged or not.
P j k is the chance that j given positions are flagged and k others are not, and
flagged positions hold members of the group A. In the election that favors a member
a, α j k is the chance that a stands at a given position while j other given
positions are flagged and k are not. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv
variable {L b d : ℕ} {P α : ℕ → ℕ → ℝ}

structure Flags (b : ℕ) (P α : ℕ → ℕ → ℝ) : Prop where
  one : P 0 0 = 1
  split : ∀ j k, j+k < b → P (j+1) k + P j (k+1) = P j k
  asplit : ∀ j k, j+k+1 < b → α (j+1) k + α j (k+1) = α j k
  zero : ∀ k, k ≤ b → 0 ≤ P 0 k
  apos : ∀ j k, j+k+1 ≤ b → 0 ≤ α j k
  room : ∀ j k, j+k+1 ≤ b → ((j:ℝ)+1)*α j k ≤ P (j+1) k

theorem Flags.pos (h : Flags b P α) {j k : ℕ} (hj : j+k ≤ b) : 0 ≤ P j k := by
  rcases j with _ | j
  · exact h.zero k (by omega)
  · exact (mul_nonneg (by positivity) (h.apos j k (by omega))).trans (h.room j k (by omega))

/-- Weight of the names N when all members of A are treated alike. -/
def flagW (b : ℕ) (P : ℕ → ℕ → ℝ) (A N : Finset (Fin L)) : ℝ :=
  if N.card ≤ b then P (N ∩ A).card (N ∩ Aᶜ).card /
    (falling A.card (N ∩ A).card * falling Aᶜ.card (N ∩ Aᶜ).card) else 0

/-- Weight of the names N when a is favored. -/
def favorW (b : ℕ) (P α : ℕ → ℕ → ℝ) (A : Finset (Fin L)) (a : Fin L) (N : Finset (Fin L)) : ℝ :=
  if N.card ≤ b then (if a ∈ N then α (N ∩ A.erase a).card (N ∩ Aᶜ).card else
      P (N ∩ A.erase a).card (N ∩ Aᶜ).card -
        (N ∩ A.erase a).card * α ((N ∩ A.erase a).card-1) (N ∩ Aᶜ).card) /
    (falling (A.erase a).card (N ∩ A.erase a).card * falling Aᶜ.card (N ∩ Aᶜ).card) else 0

/-- Weight of the names N when a stands alone among the group, with chance q at every place. -/
def aloneW (b : ℕ) (q : ℝ) (A : Finset (Fin L)) (a : Fin L) (N : Finset (Fin L)) : ℝ :=
  if N ∩ A.erase a = ∅ then
    (if a ∈ N then q else ((b-N.card:ℕ):ℝ)*q) / falling Aᶜ.card (N ∩ Aᶜ).card else 0

variable {A N Y : Finset (Fin L)} {a c : Fin L}

/-- One more name from Y. -/
theorem fill_new {x D : ℝ} (h : (N ∩ Y).card < Y.card) :
    ∑ _c ∈ Y \ N, x/(falling Y.card ((N ∩ Y).card+1) * D) =
      x/(falling Y.card (N ∩ Y).card * D) := by
  rw [sum_const,card_sdiff,nsmul_eq_mul,falling_succ]
  have h1 : ((Y.card-(N ∩ Y).card:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 := (falling_pos h.le).ne'
  by_cases h3 : D = 0
  · simp [h3]
  · field_simp

theorem fill_new' {x D : ℝ} (h : (N ∩ Y).card < Y.card) :
    ∑ _c ∈ Y \ N, x/(D * falling Y.card ((N ∩ Y).card+1)) =
      x/(D * falling Y.card (N ∩ Y).card) := by
  simp only [mul_comm D]; exact fill_new h

theorem card_add (hc : c ∈ Y) (hN : c ∉ N) : (insert c N ∩ Y).card = (N ∩ Y).card+1 := by
  rw [insert_inter_of_mem hc,card_insert_of_notMem fun e => hN (mem_inter.mp e).1]

theorem inter_add (hc : c ∉ Y) : insert c N ∩ Y = N ∩ Y := insert_inter_of_notMem hc

theorem parts_card (A N : Finset (Fin L)) : (N ∩ A).card + (N ∩ Aᶜ).card = N.card := by
  rw [← sdiff_eq_inter_compl]; exact card_inter_add_card_sdiff _ _

theorem erase_part (ha : a ∈ A) (hN : a ∈ N) : (N ∩ A).card = (N ∩ A.erase a).card+1 := by
  have : N ∩ A.erase a = (N ∩ A).erase a := by ext c; simp only [mem_inter,mem_erase]; tauto
  rw [this,card_erase_of_mem (mem_inter.mpr ⟨hN,ha⟩)]
  have : 0 < (N ∩ A).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hN,ha⟩⟩
  omega

theorem erase_part' (hN : a ∉ N) : N ∩ A.erase a = N ∩ A := by
  ext c; simp only [mem_inter,mem_erase]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => hN (e ▸ h.1),h.2⟩⟩

theorem part_le (N Y : Finset (Fin L)) : (N ∩ Y).card ≤ N.card := card_le_card inter_subset_left

theorem flag_nonneg (h : Flags b P α) (A N : Finset (Fin L)) : 0 ≤ flagW b P A N := by
  unfold flagW
  split
  · rename_i hN
    exact div_nonneg (h.pos (by rw [parts_card]; exact hN))
      (mul_nonneg (falling_nonneg _ _) (falling_nonneg _ _))
  · exact le_rfl

theorem flag_empty (h : Flags b P α) (A : Finset (Fin L)) : flagW b P A ∅ = 1 := by
  simp [flagW,h.one,falling]

theorem flag_step (h : Flags b P α) (hA : b ≤ A.card) (hB : b ≤ Aᶜ.card) (hN : N.card < b) :
    ∑ c ∈ univ \ N, flagW b P A (insert c N) = flagW b P A N := by
  have h1 : univ \ N = (A \ N) ∪ (Aᶜ \ N) := by
    ext c; simp only [mem_sdiff,mem_univ,true_and,mem_union,mem_compl]; tauto
  have h2 : Disjoint (A \ N) (Aᶜ \ N) := disjoint_of_subset_left sdiff_subset
    (disjoint_of_subset_right sdiff_subset disjoint_compl_right)
  have hp := parts_card A N
  have hs := h.split (N ∩ A).card (N ∩ Aᶜ).card (by omega)
  have e1 : ∀ c ∈ A \ N, flagW b P A (insert c N) = P ((N ∩ A).card+1) (N ∩ Aᶜ).card /
      (falling A.card ((N ∩ A).card+1) * falling Aᶜ.card (N ∩ Aᶜ).card) := fun c hc => by
    obtain ⟨hcA,hcN⟩ := mem_sdiff.mp hc
    unfold flagW
    rw [if_pos (by rw [card_insert_of_notMem hcN]; omega),card_add hcA hcN,
      inter_add (by simpa using hcA)]
  have e2 : ∀ c ∈ Aᶜ \ N, flagW b P A (insert c N) = P (N ∩ A).card ((N ∩ Aᶜ).card+1) /
      (falling A.card (N ∩ A).card * falling Aᶜ.card ((N ∩ Aᶜ).card+1)) := fun c hc => by
    obtain ⟨hcA,hcN⟩ := mem_sdiff.mp hc
    unfold flagW
    rw [if_pos (by rw [card_insert_of_notMem hcN]; omega),card_add hcA hcN,
      inter_add (mem_compl.mp hcA)]
  rw [h1,sum_union h2,sum_congr rfl e1,sum_congr rfl e2,fill_new (by omega),fill_new' (by omega),
    ← add_div,hs]
  unfold flagW
  rw [if_pos hN.le]

theorem favor_nonneg (h : Flags b P α) (ha : a ∈ A) (N : Finset (Fin L)) :
    0 ≤ favorW b P α A a N := by
  unfold favorW
  split
  · rename_i hN
    refine div_nonneg ?_ (mul_nonneg (falling_nonneg _ _) (falling_nonneg _ _))
    have hp := parts_card A N
    split
    · rename_i haN
      have := erase_part ha haN
      exact h.apos _ _ (by omega)
    · rename_i haN
      rw [erase_part' haN]
      rcases hj : (N ∩ A).card with _ | j
      · rw [Nat.cast_zero,zero_mul,sub_zero]
        exact h.pos (by omega)
      · have := h.room j (N ∩ Aᶜ).card (by omega)
        rw [Nat.add_sub_cancel]
        push_cast
        linarith
  · exact le_rfl

theorem favor_empty (h : Flags b P α) (A : Finset (Fin L)) (a : Fin L) :
    favorW b P α A a ∅ = 1 := by simp [favorW,h.one,falling]

theorem favor_step (h : Flags b P α) (ha : a ∈ A) (hA : b < A.card) (hB : b ≤ Aᶜ.card)
    (hN : N.card < b) : ∑ c ∈ univ \ N, favorW b P α A a (insert c N) = favorW b P α A a N := by
  have hK : (A.erase a).card = A.card-1 := card_erase_of_mem ha
  have h2 : Disjoint (A.erase a \ N) (Aᶜ \ N) := disjoint_of_subset_left
    (sdiff_subset.trans (erase_subset _ _)) (disjoint_of_subset_right sdiff_subset disjoint_compl_right)
  have hp := parts_card A N
  have hj := part_le N (A.erase a)
  have hk := part_le N Aᶜ
  set j := (N ∩ A.erase a).card with hjd
  set k := (N ∩ Aᶜ).card with hkd
  have haC : a ∉ Aᶜ := by simpa using ha
  by_cases haN : a ∈ N
  · have hc := erase_part ha haN
    have h1 : univ \ N = (A.erase a \ N) ∪ (Aᶜ \ N) := by
      ext c; simp only [mem_sdiff,mem_univ,true_and,mem_union,mem_compl,mem_erase]
      constructor
      · intro hc
        by_cases hcA : c ∈ A
        · exact .inl ⟨⟨fun e => hc (e ▸ haN),hcA⟩,hc⟩
        · exact .inr ⟨hcA,hc⟩
      · rintro (h | h) <;> exact h.2
    have e1 : ∀ c ∈ A.erase a \ N, favorW b P α A a (insert c N) = α (j+1) k /
        (falling (A.erase a).card (j+1) * falling Aᶜ.card k) := fun c hc => by
      obtain ⟨hcA,hcN⟩ := mem_sdiff.mp hc
      unfold favorW
      rw [if_pos (by rw [card_insert_of_notMem hcN]; omega),if_pos (mem_insert_of_mem haN),
        card_add hcA hcN,inter_add (by simpa using (mem_erase.mp hcA).2)]
    have e2 : ∀ c ∈ Aᶜ \ N, favorW b P α A a (insert c N) = α j (k+1) /
        (falling (A.erase a).card j * falling Aᶜ.card (k+1)) := fun c hc => by
      obtain ⟨hcA,hcN⟩ := mem_sdiff.mp hc
      unfold favorW
      rw [if_pos (by rw [card_insert_of_notMem hcN]; omega),if_pos (mem_insert_of_mem haN),
        card_add hcA hcN,inter_add fun e => mem_compl.mp hcA (mem_erase.mp e).2]
    rw [h1,sum_union h2,sum_congr rfl e1,sum_congr rfl e2,fill_new (by omega),fill_new' (by omega),
      ← add_div,h.asplit j k (by omega)]
    unfold favorW
    rw [if_pos hN.le,if_pos haN]
  · have hc := congrArg card (erase_part' (A:=A) haN)
    have h1 : univ \ N = insert a ((A.erase a \ N) ∪ (Aᶜ \ N)) := by
      ext c; simp only [mem_sdiff,mem_univ,true_and,mem_union,mem_compl,mem_erase,mem_insert]
      constructor
      · intro hc
        by_cases hca : c = a
        · exact .inl hca
        by_cases hcA : c ∈ A
        · exact .inr (.inl ⟨⟨hca,hcA⟩,hc⟩)
        · exact .inr (.inr ⟨hcA,hc⟩)
      · rintro (h | h | h)
        · rw [h]; exact haN
        · exact h.2
        · exact h.2
    have h3 : a ∉ (A.erase a \ N) ∪ (Aᶜ \ N) := by simp [ha]
    have e0 : favorW b P α A a (insert a N) = α j k /
        (falling (A.erase a).card j * falling Aᶜ.card k) := by
      unfold favorW
      rw [if_pos (by rw [card_insert_of_notMem haN]; omega),if_pos (mem_insert_self _ _),
        inter_add (notMem_erase _ _),inter_add haC]
    have ha' (c) (hca : c ≠ a) : a ∉ insert c N := by simp [haN,hca.symm]
    have e1 : ∀ c ∈ A.erase a \ N, favorW b P α A a (insert c N) =
        (P (j+1) k - ((j:ℝ)+1)*α j k) /
        (falling (A.erase a).card (j+1) * falling Aᶜ.card k) := fun c hc => by
      obtain ⟨hcA,hcN⟩ := mem_sdiff.mp hc
      unfold favorW
      rw [if_pos (by rw [card_insert_of_notMem hcN]; omega),if_neg (ha' c (mem_erase.mp hcA).1),
        card_add hcA hcN,inter_add (by simpa using (mem_erase.mp hcA).2),Nat.add_sub_cancel]
      push_cast; rfl
    have e2 : ∀ c ∈ Aᶜ \ N, favorW b P α A a (insert c N) = (P j (k+1) - j*α (j-1) (k+1)) /
        (falling (A.erase a).card j * falling Aᶜ.card (k+1)) := fun c hc => by
      obtain ⟨hcA,hcN⟩ := mem_sdiff.mp hc
      unfold favorW
      rw [if_pos (by rw [card_insert_of_notMem hcN]; omega),
        if_neg (ha' c fun e => mem_compl.mp hcA (e ▸ ha)),
        card_add hcA hcN,inter_add fun e => mem_compl.mp hcA (mem_erase.mp e).2]
    rw [h1,sum_insert h3,sum_union h2,e0,sum_congr rfl e1,sum_congr rfl e2,fill_new (by omega),
      fill_new' (by omega),← add_div,← add_div]
    unfold favorW
    rw [if_pos hN.le,if_neg haN,← hjd,← hkd]
    congr 1
    have hs := h.split j k (by omega)
    rcases hj0 : j with _ | i
    · rw [hj0] at hs; push_cast; linarith
    · have h4 := h.asplit i k (by omega)
      rw [hj0] at hs
      rw [Nat.add_sub_cancel]
      push_cast
      linear_combination hs - ((i:ℝ)+1)*h4

theorem alone_nonneg {q : ℝ} (hq : 0 ≤ q) (A : Finset (Fin L)) (a : Fin L) (N : Finset (Fin L)) :
    0 ≤ aloneW b q A a N := by
  have := falling_nonneg Aᶜ.card (N ∩ Aᶜ).card
  unfold aloneW
  split
  · split <;> positivity
  · exact le_rfl

theorem alone_step (q : ℝ) (ha : a ∈ A) (hB : b ≤ Aᶜ.card) (hN : N.card < b) :
    ∑ c ∈ univ \ N, aloneW b q A a (insert c N) = aloneW b q A a N := by
  have hk := part_le N Aᶜ
  have haC : a ∉ Aᶜ := by simpa using ha
  by_cases hE : N ∩ A.erase a = ∅
  swap
  · have h1 (c : Fin L) : aloneW b q A a (insert c N) = 0 := by
      unfold aloneW
      refine if_neg fun e => hE (subset_empty.mp ?_)
      rw [← e]
      exact inter_subset_inter_right (subset_insert _ _)
    simp only [h1,sum_const_zero]
    unfold aloneW
    rw [if_neg hE]
  have h0 : ∀ c ∈ A.erase a, aloneW b q A a (insert c N) = 0 := fun c hc => by
    unfold aloneW
    refine if_neg fun e => ?_
    have : c ∈ insert c N ∩ A.erase a := mem_inter.mpr ⟨mem_insert_self _ _,hc⟩
    rw [e] at this
    exact notMem_empty _ this
  have h2 : ∀ c ∈ Aᶜ \ N, aloneW b q A a (insert c N) =
      (if a ∈ N then q else ((b-(N.card+1):ℕ):ℝ)*q) /
        (1 * falling Aᶜ.card ((N ∩ Aᶜ).card+1)) := fun c hc => by
    obtain ⟨hcA,hcN⟩ := mem_sdiff.mp hc
    have hca : a ≠ c := fun e => mem_compl.mp hcA (e ▸ ha)
    unfold aloneW
    rw [inter_add fun e => mem_compl.mp hcA (mem_erase.mp e).2,if_pos hE,card_add hcA hcN,
      card_insert_of_notMem hcN,one_mul]
    simp only [mem_insert,hca,false_or]
  by_cases haN : a ∈ N
  · have h1 : ∑ c ∈ univ \ N, aloneW b q A a (insert c N) =
        ∑ c ∈ Aᶜ \ N, aloneW b q A a (insert c N) := by
      refine (sum_subset (sdiff_subset_sdiff (subset_univ _) subset_rfl) fun c hc hn => ?_).symm
      have hcN := (mem_sdiff.mp hc).2
      refine h0 c (mem_erase.mpr ⟨fun e => hcN (e ▸ haN),?_⟩)
      by_contra hcA
      exact hn (mem_sdiff.mpr ⟨mem_compl.mpr hcA,hcN⟩)
    rw [h1,sum_congr rfl h2,fill_new' (by omega),one_mul]
    unfold aloneW
    rw [if_pos hE,if_pos haN,if_pos haN]
  · have h1 : ∑ c ∈ univ \ N, aloneW b q A a (insert c N) =
        ∑ c ∈ insert a (Aᶜ \ N), aloneW b q A a (insert c N) := by
      refine (sum_subset (fun c hc => ?_) fun c hc hn => ?_).symm
      · refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
        rcases mem_insert.mp hc with e | e
        · rw [e]; exact haN
        · exact (mem_sdiff.mp e).2
      · have hcN := (mem_sdiff.mp hc).2
        refine h0 c (mem_erase.mpr ⟨fun e => hn (by rw [e]; exact mem_insert_self _ _),?_⟩)
        by_contra hcA
        exact hn (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_compl.mpr hcA,hcN⟩))
    rw [h1,sum_insert (by simp [ha]),sum_congr rfl h2,fill_new' (by omega),one_mul]
    unfold aloneW
    rw [inter_add (notMem_erase _ _),if_pos hE,if_pos hE,if_pos (mem_insert_self _ _),if_neg haN,
      if_neg haN,
      inter_add haC,← add_div]
    congr 1
    have : ((b-N.card:ℕ):ℝ) = ((b-(N.card+1):ℕ):ℝ)+1 := by
      rw [show b-N.card = b-(N.card+1)+1 by omega]; push_cast; ring
    rw [this]; ring

theorem falling_first {n j : ℕ} (hn : 0 < n) : falling n (j+1) = n * falling (n-1) j := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+1 := ⟨n-1,by omega⟩
  unfold falling
  rw [Nat.succ_descFactorial_succ]; push_cast; simp

/-- A favored member is not more visible than the others, and the loss is small. -/
theorem favor_le (h : Flags b P α) (ha : a ∈ A) (hA : d < A.card) {η : ℝ} (hη : 0 ≤ η)
    (hd : d ≤ b) (h1 : ∀ j k, j+k+1 ≤ d → A.card*α j k ≤ P (j+1) k)
    (h2 : ∀ j k, j+k+1 ≤ d →
      ((j:ℝ)+1)*(P (j+1) k - A.card*α j k) ≤ η*((A.card:ℝ)-d)*P (j+1) k) (hN : N.card ≤ d) :
    favorW b P α A a N ≤ (1+η)*flagW b P A N := by
  have hK : (A.erase a).card = A.card-1 := card_erase_of_mem ha
  have hK0 : 0 < A.card := by omega
  have hK0' : (0:ℝ) < A.card := Nat.cast_pos.mpr hK0
  have hp := parts_card A N
  have hk := part_le N Aᶜ
  have hf := falling_nonneg Aᶜ.card (N ∩ Aᶜ).card
  unfold favorW flagW
  rw [if_pos (hN.trans hd),if_pos (hN.trans hd)]
  by_cases haN : a ∈ N
  · have hj := erase_part ha haN
    rw [if_pos haN,hj,falling_first hK0,hK]
    set j := (N ∩ A.erase a).card
    set k := (N ∩ Aᶜ).card
    have h3 := h1 j k (by omega)
    have h4 := h.pos (j:=j+1) (k:=k) (by omega)
    have hg : 0 < falling (A.card-1) j := falling_pos (by omega)
    have h5 : α j k ≤ (1+η)*(P (j+1) k/A.card) := by
      have : α j k ≤ P (j+1) k/A.card := by rw [le_div_iff₀ hK0']; linarith
      have h6 : 0 ≤ η*(P (j+1) k/A.card) := by positivity
      linarith
    calc _ ≤ ((1+η)*(P (j+1) k/A.card))/(falling (A.card-1) j * falling Aᶜ.card k) :=
          div_le_div_of_nonneg_right h5 (mul_nonneg hg.le hf)
      _ = _ := by
          by_cases h7 : falling Aᶜ.card k = 0
          · rw [h7]; simp only [mul_zero,div_zero]
          · field_simp
  · rw [if_neg haN,erase_part' haN,hK]
    set j := (N ∩ A).card
    set k := (N ∩ Aᶜ).card
    have h4 := h.pos (j:=j) (k:=k) (by omega)
    have hjK : j < A.card := by omega
    have hg : 0 < falling (A.card-1) j := falling_pos (by omega)
    have hg' : 0 < falling A.card j := falling_pos hjK.le
    have hKj : (0:ℝ) < (A.card:ℝ)-j := by
      have : (j:ℝ) < A.card := by exact_mod_cast hjK
      linarith
    have e1 : A.card*falling (A.card-1) j = ((A.card:ℝ)-j)*falling A.card j := by
      rw [← falling_first hK0,falling_succ,Nat.cast_sub hjK.le]
    have h5 : (P j k - j*α (j-1) k)*A.card ≤ (1+η)*P j k*((A.card:ℝ)-j) := by
      rcases hj0 : j with _ | i
      · rw [hj0] at h4
        have : 0 ≤ η*P 0 k*A.card := by positivity
        push_cast; linarith
      · have h3 := h2 i k (by omega)
        rw [Nat.add_sub_cancel]
        rw [hj0] at h4 hKj
        push_cast at hKj ⊢
        have h6 : η*((A.card:ℝ)-d)*P (i+1) k ≤ η*((A.card:ℝ)-(i+1))*P (i+1) k := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hη) h4
          have : ((i:ℝ)+1) ≤ d := by exact_mod_cast (by omega : i+1 ≤ d)
          linarith
        nlinarith
    have h6 : falling A.card j = A.card*falling (A.card-1) j/((A.card:ℝ)-j) := by
      rw [e1]; field_simp
    rw [h6]
    calc _ ≤ ((1+η)*P j k*((A.card:ℝ)-j)/A.card)/(falling (A.card-1) j * falling Aᶜ.card k) :=
          div_le_div_of_nonneg_right ((le_div_iff₀ hK0').mpr h5) (mul_nonneg hg.le hf)
      _ = _ := by
          by_cases h7 : falling Aᶜ.card k = 0
          · rw [h7,mul_zero,mul_zero,div_zero,div_zero,mul_zero]
          · have h8 := hKj.ne'
            have h9 := hg.ne'
            clear h5 h6 e1 h1 h2
            generalize (A.card:ℝ)-j = s at h8 ⊢
            generalize falling (A.card-1) j = f at h9 ⊢
            generalize falling Aᶜ.card k = D at h7 ⊢
            generalize P j k = x
            field_simp

/-- When α agrees with the group average, a few names have the same weight in all elections. -/
theorem favor_eq (ha : a ∈ A) (hA : d < A.card) (h1 : ∀ j k, j+k+1 ≤ d → A.card*α j k = P (j+1) k)
    (hN : N.card ≤ d) : favorW b P α A a N = flagW b P A N := by
  have hK : (A.erase a).card = A.card-1 := card_erase_of_mem ha
  have hK0 : 0 < A.card := by omega
  have hK0' : (A.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK0.ne'
  have hp := parts_card A N
  unfold favorW flagW
  congr 1
  by_cases haN : a ∈ N
  · have hj := erase_part ha haN
    rw [if_pos haN,hj,falling_first hK0,hK,← h1 _ _ (by omega)]
    set j := (N ∩ A.erase a).card
    set k := (N ∩ Aᶜ).card
    have hg : falling (A.card-1) j ≠ 0 := (falling_pos (by omega)).ne'
    by_cases h7 : falling Aᶜ.card k = 0
    · rw [h7]; simp only [mul_zero,div_zero]
    · field_simp
  · rw [if_neg haN,erase_part' haN,hK]
    set j := (N ∩ A).card
    set k := (N ∩ Aᶜ).card
    have hjK : j < A.card := by omega
    have hg : falling (A.card-1) j ≠ 0 := (falling_pos (by omega)).ne'
    have hg' : falling A.card j ≠ 0 := (falling_pos hjK.le).ne'
    have e1 : A.card*falling (A.card-1) j = ((A.card:ℝ)-j)*falling A.card j := by
      rw [← falling_first hK0,falling_succ,Nat.cast_sub hjK.le]
    have h5 : (P j k - j*α (j-1) k)*A.card = P j k*((A.card:ℝ)-j) := by
      rcases hj0 : j with _ | i
      · push_cast; ring
      · have h3 := h1 i k (by omega)
        rw [Nat.add_sub_cancel,← h3]
        push_cast; ring
    by_cases h7 : falling Aᶜ.card k = 0
    · rw [h7]; simp only [mul_zero,div_zero]
    · rw [div_eq_div_iff (mul_ne_zero hg h7) (mul_ne_zero hg' h7)]
      refine mul_left_cancel₀ hK0' ?_
      linear_combination (falling A.card j*falling Aᶜ.card k)*h5 - (P j k*falling Aᶜ.card k)*e1

#print axioms JointRanks.Rare.flag_step
#print axioms JointRanks.Rare.favor_step
#print axioms JointRanks.Rare.alone_step
#print axioms JointRanks.Rare.favor_le
#print axioms JointRanks.Rare.favor_eq
end JointRanks.Rare
