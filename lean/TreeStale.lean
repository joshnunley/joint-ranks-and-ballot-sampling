import TreePattern

/-! Three bounds on the chance that a companion of the distinguished name repeats
in the history of a reading procedure. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p : ℝ}

theorem fresh_mono {N N' : Fin T → Finset (Fin L)} (hN : ∀ j, N' j ⊆ N j) {a : Fin L}
    (h : Fresh N a) : Fresh N' a := fun j hj i hij =>
  disjoint_of_subset_left (erase_subset_erase _ (hN j)) (disjoint_of_subset_right (hN i)
    (h j (hN j hj) i hij))

theorem seen_lead {S : Entries (Fin L)} {G : Perm (Fin L)} (hm : matches_ S G) :
    names (cut h S) ⊆ lead h G := by
  intro c hc
  obtain ⟨i,hi⟩ := mem_names.mp hc
  obtain ⟨h1,h2⟩ := mem_filter.mp hi
  exact mem_lead.mpr ⟨i,h2,hm _ h1⟩

/-- Reading less than the complete draws cannot raise the chance. -/
theorem spoiled_full (hs : Sizes L K h p) {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L}
    (ha : a ∈ A) (t : Tree T (L+o)) :
    fold hs.le (fun S _ => spoiled p h A a S) t (fun _ => ∅) ≤
      (T:ℝ)*((T:ℝ)-1)*((h*p)^2/((L:ℝ)-K)) := by
  classical
  refine le_trans ?_ (stale_chance (T:=T) hs hA ha)
  have h1 := process (hh:=hs.le) (rowLaw p h A a)
    (fun S (_ : Fin (L+o) → ℝ) => if Fresh (seen h S) a then (0:ℝ) else 1) t (fun _ => ∅)
  refine (le_of_eq h1.symm).trans ?_
  refine sampled_mono (rowLaw_nonneg hs.p0 hs.p1 h A a) fun x => ?_
  have h2 : fits (fun _ => ∅ : History T L) x = 1 := by
    unfold fits
    exact prod_eq_one fun j _ => if_pos fun e he => absurd he (notMem_empty e)
  rw [h2,one_mul]
  by_cases hf : Fresh (fun j => lead h (x j)) a
  · have hf' : Fresh (seen h (trace hs.le x t fun _ => ∅)) a :=
      fresh_mono (fun j => seen_lead (trace_matches x t _
        (fun j e he => absurd he (notMem_empty e)) j)) hf
    rw [if_pos hf,if_pos hf']
  · rw [if_neg hf]; split <;> norm_num

/-- The part of the law on marked draws. -/
def markLaw (p : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (G : Perm (Fin L)) : ℝ :=
  if G ∈ markedIn h A a then p/(markedIn h A a).card else 0

theorem mark_chance (p : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (E : Entries (Fin L)) :
    chance (markLaw p h A a) E = p/(markedIn h A a).card * count (markedIn h A a) E := by
  unfold chance count markLaw
  have h1 (G : Perm (Fin L)) : (if G ∈ markedIn h A a then p/(markedIn h A a).card else 0) *
      (if matches_ E G then 1 else 0) =
      if G ∈ (markedIn h A a).filter (matches_ E) then p/(markedIn h A a).card else 0 := by
    by_cases hG : G ∈ markedIn h A a <;> by_cases hm : matches_ E G <;> simp [hG,hm]
  simp only [h1]
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_comm]

theorem row_chance (p : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (E : Entries (Fin L)) :
    chance (rowLaw p h A a) E = (1-p)/(onlyIn h (A.erase a)).card * count (onlyIn h (A.erase a)) E +
      chance (markLaw p h A a) E := by
  rw [mark_chance]; exact law_count p h A a E

/-- An ordinary draw shows neither the distinguished name nor any name outside A. -/
theorem ordinary_zero {A : Finset (Fin L)} {a : Fin L} {E : Entries (Fin L)} {i c : Fin L}
    (hi : i.val < h) (hc : c ∉ A.erase a) (hE : (i,c) ∈ E) :
    count (onlyIn h (A.erase a)) E = 0 :=
  card_eq_zero.mpr (filter_eq_empty_iff.mpr fun G hG hm => hc (by
    have h1 := (mem_filter.mp hG).2 i hi
    rwa [show G i = c from hm _ hE] at h1))

theorem mark_find (hp : 0 ≤ p) (hh : h ≤ L) {A : Finset (Fin L)} {a : Fin L} {N : ℕ} (hN : N < h)
    {E : Entries (Fin L)} (hE : E.card ≤ N) {i : Fin L} (hi : i.val < h) (hiE : i ∉ places E)
    (c : Fin L) :
    chance (markLaw p h A a) (insert (i,c) E) ≤ 1/((h:ℝ)-N) * chance (markLaw p h A a) E := by
  have hd : (0:ℝ) < (h:ℝ)-N := by
    have : (N:ℝ) < h := by exact_mod_cast hN
    linarith
  rw [mark_chance,mark_chance,← mul_assoc,mul_comm (1/_),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hp (Nat.cast_nonneg _))
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hd]
  have h1 := step_place (c:=c) (markedIn_top (h:=h) A a) (mem_filter.mpr ⟨mem_univ _,hi⟩) hiE
  have h2 : h - N ≤ (top L h \ places E).card := by
    have h3 := le_card_sdiff (places E) (top L h)
    have h4 : (places E).card ≤ E.card := card_image_le
    rw [top_card hh] at h3
    omega
  have h5 : ((h-N:ℕ):ℝ) * count (markedIn h A a) (insert (i,c) E) ≤ count (markedIn h A a) E := by
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans h1
  rw [Nat.cast_sub hN.le] at h5
  linarith

theorem mark_match (hp : 0 ≤ p) {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L} (ha : a ∈ A)
    {N : ℕ} (hN : K+N < L) {E : Entries (Fin L)} (hE : E.card ≤ N) (i : Fin L) {c : Fin L}
    (hc : c ∉ A) (hcE : c ∉ names E) :
    chance (markLaw p h A a) (insert (i,c) E) ≤
      1/((L:ℝ)-K-N) * chance (markLaw p h A a) E := by
  have hd : (0:ℝ) < (L:ℝ)-K-N := by
    have : (K:ℝ)+N < L := by exact_mod_cast hN
    linarith
  rw [mark_chance,mark_chance,← mul_assoc,mul_comm (1/_),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hp (Nat.cast_nonneg _))
  rw [one_div,← div_eq_inv_mul,le_div_iff₀ hd]
  have h1 := step_name (i:=i) (markedIn_free (h:=h) ha) (mem_sdiff.mpr ⟨mem_univ c,hc⟩) hcE
  have h2 : L - K - N ≤ ((univ \ A) \ names E).card := by
    have h3 := le_card_sdiff (names E) (univ \ A)
    have h4 : (names E).card ≤ E.card := card_image_le
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hA] at h3
    omega
  have h5 : ((L-K-N:ℕ):ℝ) * count (markedIn h A a) (insert (i,c) E) ≤ count (markedIn h A a) E := by
    exact_mod_cast (Nat.mul_le_mul_right _ h2).trans h1
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at h5
  linarith

theorem markLaw_nonneg (hp : 0 ≤ p) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (G : Perm (Fin L)) :
    0 ≤ markLaw p h A a G := by unfold markLaw; split <;> positivity

theorem markLaw_total (hp : 0 ≤ p) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) :
    ∑ G, markLaw p h A a G ≤ p := by
  unfold markLaw
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  by_cases h0 : ((markedIn h A a).card:ℝ) = 0
  · rw [h0,zero_mul]; exact hp
  · exact le_of_eq (by field_simp)

theorem row_mark_le (hs : Sizes L K h p) (A : Finset (Fin L)) (a : Fin L) (E : Entries (Fin L)) :
    chance (markLaw p h A a) E ≤ chance (rowLaw p h A a) E := by
  rw [row_chance]
  have : 0 ≤ 1-p := by linarith [hs.p1]
  have : 0 ≤ (1-p)/((onlyIn h (A.erase a)).card:ℝ) * count (onlyIn h (A.erase a)) E := by positivity
  linarith

/-- What a spoiled history contains. -/
theorem spoiled_pattern (_hs : Sizes L K h p) {A : Finset (Fin L)} {a : Fin L} {S : History T L}
    (h0 : trueWeight p h A a S ≠ 0) (hf : ¬ Fresh (seen h S) a) :
    ∃ j k, j ≠ k ∧ a ∈ seen h S j ∧ ∃ c, c ∉ A ∧ c ∈ seen h S j ∧ c ∈ seen h S k := by
  unfold Fresh at hf
  push Not at hf
  obtain ⟨j,hj,k,hkj,hd⟩ := hf
  obtain ⟨c,hc,hck⟩ := not_disjoint_iff.mp hd
  obtain ⟨hca,hcj⟩ := mem_erase.mp hc
  refine ⟨j,k,hkj.symm,hj,c,?_,hcj,hck⟩
  have h1 := prod_ne_zero_iff.mp h0 j (mem_univ j)
  obtain ⟨G,_,hG⟩ := exists_ne_zero_of_sum_ne_zero h1
  have hG1 := left_ne_zero_of_mul hG
  have hG2 : matches_ (S j) G := by
    by_contra h
    exact right_ne_zero_of_mul hG (if_neg h)
  exact lead_companion hG1 (seen_lead hG2 hj) (seen_lead hG2 hcj) hca

/-- A limit on the total number of reads. -/
theorem spoiled_total (hs : Sizes L K h p) {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L}
    (ha : a ∈ A) {N : ℕ} (hNh : N < h) (hNL : K+N < L) {limit : Asked T (L+o) → Prop}
    (hc : Closed limit) (hN : ∀ R, limit R → ∑ j, (R j).card ≤ N) (t : Tree T (L+o))
    (ht : t.legal limit fun _ => ∅) :
    fold hs.le (fun S _ => spoiled p h A a S) t (fun _ => ∅) ≤
      (N:ℝ)^2*(1/((h:ℝ)-N)*(N*(1/((L:ℝ)-K-N)))) := by
  classical
  have hd1 : (0:ℝ) < (h:ℝ)-N := by
    have : (N:ℝ) < h := by exact_mod_cast hNh
    linarith
  have hd2 : (0:ℝ) < (L:ℝ)-K-N := by
    have : (K:ℝ)+N < L := by exact_mod_cast hNL
    linarith
  have key := pattern_bound (J:=univ) (ρ:=fun _ : Fin T => rowLaw p h A a) (hh:=hs.le) (o:=o)
    (by have := hs.room; have := hs.small; omega) ha (fun _ => rowLaw_nonneg hs.p0 hs.p1 h A a)
    (N:=N) (e₁:=1/((h:ℝ)-N)) (e₂:=1/((L:ℝ)-K-N)) (by positivity) (by positivity)
    (fun j _ E hE i hi hiE => by
      rw [row_chance,ordinary_zero hi (notMem_erase a A) (mem_insert_self _ _),Nat.cast_zero,
        mul_zero,zero_add]
      exact (mark_find hs.p0 hs.le hNh hE hi hiE a).trans
        (mul_le_mul_of_nonneg_left (row_mark_le hs A a E) (by positivity)))
    (fun j _ E hE i hi c hcA hcE => by
      rw [row_chance,ordinary_zero hi (fun e => hcA (mem_of_mem_erase e)) (mem_insert_self _ _),
        Nat.cast_zero,mul_zero,zero_add]
      exact (mark_match hs.p0 hA ha hNL hE i hcA hcE).trans
        (mul_le_mul_of_nonneg_left (row_mark_le hs A a E) (by positivity)))
    hc hN t ht
  rw [prod_congr rfl fun _ _ => rowLaw_total hs hA ha,prod_const_one,one_mul] at key
  refine (fold_mono (limit:=limit) (fun R S q _ _ _ => ?_) t _ _ ht (within_empty _)).trans key
  unfold spoiled
  by_cases h0 : trueWeight p h A a S = 0
  · have h1 : ∏ k, chance (rowLaw p h A a) (S k) = 0 := h0
    rw [h0,h1,zero_mul,zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (trueWeight_nonneg hs A a S)
    by_cases hf : Fresh (seen h S) a
    · rw [if_pos hf]; split <;> norm_num
    · obtain ⟨j,k,hjk,hj,c,hcA,hcj,hck⟩ := spoiled_pattern hs h0 hf
      rw [if_neg hf,if_pos ⟨⟨j,mem_univ j,hj⟩,⟨j,mem_univ j,k,mem_univ k,hjk,c,hcA,hcj,hck⟩⟩]

/-- A limit on the reads of every draw. -/
theorem spoiled_pair (hs : Sizes L K h p) {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L}
    (ha : a ∈ A) {d : ℕ} (hNh : 2*d < h) (hNL : K+2*d < L) {limit : Asked T (L+o) → Prop}
    (hc : Closed limit) (hN : ∀ R, limit R → ∀ j, (R j).card ≤ d) (t : Tree T (L+o))
    (ht : t.legal limit fun _ => ∅) :
    fold hs.le (fun S _ => spoiled p h A a S) t (fun _ => ∅) ≤
      (T:ℝ)^2*(p^2*(((2*d:ℕ):ℝ)^2*(1/((h:ℝ)-(2*d:ℕ))*((2*d:ℕ)*(1/((L:ℝ)-K-(2*d:ℕ))))))) := by
  classical
  set N := 2*d
  have hd1 : (0:ℝ) < (h:ℝ)-N := by
    have : (N:ℝ) < h := by exact_mod_cast hNh
    linarith
  have hd2 : (0:ℝ) < (L:ℝ)-K-N := by
    have : (K:ℝ)+N < L := by exact_mod_cast hNL
    linarith
  have hp0 := hs.p0
  set v : ℝ := (N:ℝ)^2*(1/((h:ℝ)-N)*(N*(1/((L:ℝ)-K-N))))
  have hv : 0 ≤ v := by unfold v; positivity
  let P : Finset (Fin T × Fin T) := (univ : Finset (Fin T)).offDiag
  let J (jk : Fin T × Fin T) : Finset (Fin T) := {jk.1,jk.2}
  let ρ (jk : Fin T × Fin T) (l : Fin T) : Perm (Fin L) → ℝ :=
    if l ∈ J jk then markLaw p h A a else rowLaw p h A a
  have hρ (jk l G) : 0 ≤ ρ jk l G := by
    unfold ρ; split
    · exact markLaw_nonneg hp0 _ _ _ _
    · exact rowLaw_nonneg hs.p0 hs.p1 _ _ _ _
  have hpair : ∀ jk ∈ P, fold hs.le (fun S _ => (∏ l, chance (ρ jk l) (S l)) *
      if Found (J jk) a h S ∧ Matched (J jk) A h S then 1 else 0) t (fun _ => ∅) ≤ p^2*v := by
    intro jk hjk
    have hne := (mem_offDiag.mp hjk).2.2
    have key := pattern_bound (J:=J jk) (ρ:=ρ jk) (hh:=hs.le) (o:=o)
      (by have := hs.room; have := hs.small; omega) ha (hρ jk)
      (N:=N) (e₁:=1/((h:ℝ)-N)) (e₂:=1/((L:ℝ)-K-N)) (by positivity) (by positivity)
      (fun j hj E hE i hi hiE => by
        have : ρ jk j = markLaw p h A a := if_pos hj
        rw [this]
        exact mark_find hs.p0 hs.le hNh hE hi hiE a)
      (fun j hj E hE i hi c hcA hcE => by
        have : ρ jk j = markLaw p h A a := if_pos hj
        rw [this]
        exact mark_match hs.p0 hA ha hNL hE i hcA hcE)
      hc (fun R hR => by
        unfold J
        rw [sum_pair hne]
        have := hN R hR jk.1
        have := hN R hR jk.2
        omega) t ht
    refine key.trans (mul_le_mul_of_nonneg_right ?_ hv)
    have h1 : ∏ l, ∑ G, ρ jk l G = ∏ l ∈ J jk, ∑ G, markLaw p h A a G := by
      rw [← prod_subset (subset_univ (J jk))]
      · refine prod_congr rfl fun l hl => ?_
        rw [show ρ jk l = markLaw p h A a from if_pos hl]
      · intro l _ hl
        rw [show ρ jk l = rowLaw p h A a from if_neg hl]
        exact rowLaw_total hs hA ha
    rw [h1,prod_const,show (J jk).card = 2 from card_pair hne]
    exact pow_le_pow_left₀ (sum_nonneg fun G _ => markLaw_nonneg hp0 h A a G)
      (markLaw_total hp0 h A a) 2
  calc _ ≤ fold hs.le (fun S _ => ∑ jk ∈ P, (∏ l, chance (ρ jk l) (S l)) *
        if Found (J jk) a h S ∧ Matched (J jk) A h S then 1 else 0) t (fun _ => ∅) := by
        refine fold_mono (limit:=limit) (fun R S q _ _ _ => ?_) t _ _ ht (within_empty _)
        have hnn : ∀ jk ∈ P, 0 ≤ (∏ l, chance (ρ jk l) (S l)) *
            if Found (J jk) a h S ∧ Matched (J jk) A h S then (1:ℝ) else 0 := fun jk _ =>
          mul_nonneg (prod_nonneg fun l _ => chance_nonneg (hρ jk l) _) (by split <;> norm_num)
        unfold spoiled
        by_cases h0 : trueWeight p h A a S = 0
        · rw [h0,zero_mul]; exact sum_nonneg hnn
        by_cases hf : Fresh (seen h S) a
        · rw [if_pos hf,mul_zero]; exact sum_nonneg hnn
        obtain ⟨j,k,hjk,hj,c,hcA,hcj,hck⟩ := spoiled_pattern hs h0 hf
        have hm : (j,k) ∈ P := mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hjk⟩
        refine le_trans (le_of_eq ?_) (single_le_sum hnn hm)
        have hj1 : j ∈ J (j,k) := mem_insert_self _ _
        have hk1 : k ∈ J (j,k) := mem_insert_of_mem (mem_singleton_self _)
        rw [if_neg hf,if_pos ⟨⟨j,hj1,hj⟩,⟨j,hj1,k,hk1,hjk,c,hcA,hcj,hck⟩⟩]
        congr 1
        refine prod_congr rfl fun l _ => ?_
        by_cases hl : l ∈ J (j,k)
        · rw [show ρ (j,k) l = markLaw p h A a from if_pos hl]
          have hcl : c ∈ seen h S l := by
            rcases mem_insert.mp hl with e | e
            · rw [e]; exact hcj
            · rw [mem_singleton.mp e]; exact hck
          obtain ⟨i,hi⟩ := mem_names.mp hcl
          obtain ⟨h1,h2⟩ := mem_filter.mp hi
          rw [row_chance,ordinary_zero h2 (fun e => hcA (mem_of_mem_erase e)) h1,Nat.cast_zero,
            mul_zero,zero_add]
        · rw [show ρ (j,k) l = rowLaw p h A a from if_neg hl]
    _ = ∑ jk ∈ P, _ := fold_sum _ _ _ _
    _ ≤ ∑ _jk ∈ P, p^2*v := sum_le_sum hpair
    _ = (P.card:ℝ)*(p^2*v) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (T:ℝ)^2*(p^2*v) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h1 : P.card ≤ T*T := by
          unfold P; rw [offDiag_card,card_univ,Fintype.card_fin]; exact Nat.sub_le _ _
        calc (P.card:ℝ) ≤ ((T*T:ℕ):ℝ) := by exact_mod_cast h1
          _ = _ := by push_cast; ring

#print axioms JointRanks.Rare.spoiled_total
#print axioms JointRanks.Rare.spoiled_pair
end JointRanks.Rare
