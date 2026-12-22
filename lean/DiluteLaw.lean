import FlatWeight
import Mathlib.Algebra.Field.Subfield.Basic

/-! The law with a less frequent group. An ordinary list draws each name from
the group with chance ρ and from the background otherwise. A marked list has
the distinguished name at a uniform place and background names elsewhere. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h : ℕ} {p ρ : ℝ}

/-- Weight of t names from a set of size y and s names from a set of size z. -/
def mix (ρ : ℝ) (y z t s : ℕ) : ℝ := ρ^t*(1-ρ)^s/(falling y t * falling z s)

theorem mix_nonneg (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (y z t s : ℕ) : 0 ≤ mix ρ y z t s :=
  div_nonneg (mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _))
    (mul_nonneg (falling_nonneg _ _) (falling_nonneg _ _))

theorem mix_left {y z t s : ℕ} (ht : t < y ∨ ρ = 0) :
    ((y-t:ℕ):ℝ) * mix ρ y z (t+1) s = ρ * mix ρ y z t s := by
  rcases Nat.lt_or_ge t y with h | h
  · have h1 : ((y-t:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 := (falling_pos h.le).ne'
    unfold mix
    rw [falling_succ,pow_succ]
    by_cases h3 : falling z s = 0
    · simp [h3]
    · field_simp
  · have h1 := ht.resolve_left (by omega)
    rw [h1,show y-t = 0 by omega]; simp

theorem mix_right {y z t s : ℕ} (hs : s < z) :
    ((z-s:ℕ):ℝ) * mix ρ y z t (s+1) = (1-ρ) * mix ρ y z t s := by
  have h1 : ((z-s:ℕ):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 := (falling_pos hs.le).ne'
  unfold mix
  rw [falling_succ,pow_succ]
  by_cases h3 : falling y t = 0
  · simp [h3]
  · field_simp

theorem mix_left_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (y z t s : ℕ) :
    ((y-t:ℕ):ℝ) * mix ρ y z (t+1) s ≤ ρ * mix ρ y z t s := by
  rcases Nat.lt_or_ge t y with h | h
  · exact (mix_left (.inl h)).le
  · rw [show y-t = 0 by omega,Nat.cast_zero,zero_mul]
    exact mul_nonneg h0 (mix_nonneg h0 h1 _ _ _ _)

theorem mix_right_le (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (y z t s : ℕ) :
    ((z-s:ℕ):ℝ) * mix ρ y z t (s+1) ≤ (1-ρ) * mix ρ y z t s := by
  rcases Nat.lt_or_ge s z with h | h
  · exact (mix_right h).le
  · rw [show z-s = 0 by omega,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by linarith) (mix_nonneg h0 h1 _ _ _ _)

/-- Each name comes from Y with chance ρ and from Z otherwise. -/
def pairW (ρ : ℝ) (Y Z N : Finset (Fin L)) : ℝ :=
  if N ⊆ Y ∪ Z then mix ρ Y.card Z.card (N ∩ Y).card (N ∩ Z).card else 0

theorem pairW_nonneg (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (Y Z N : Finset (Fin L)) : 0 ≤ pairW ρ Y Z N := by
  unfold pairW
  split
  · exact mix_nonneg h0 h1 _ _ _ _
  · exact le_rfl

theorem pairW_empty (ρ : ℝ) (Y Z : Finset (Fin L)) : pairW ρ Y Z ∅ = 1 := by
  simp [pairW,mix,falling]

variable {Y Z N : Finset (Fin L)} {a c : Fin L}

theorem pair_left (hYZ : Disjoint Y Z) (hc : c ∈ Y) (hN : c ∉ N) : pairW ρ Y Z (insert c N) =
    if N ⊆ Y ∪ Z then mix ρ Y.card Z.card ((N ∩ Y).card+1) (N ∩ Z).card else 0 := by
  unfold pairW
  rw [insert_inter_of_mem hc,insert_inter_of_notMem (disjoint_left.mp hYZ hc),
    card_insert_of_notMem fun e => hN (mem_inter.mp e).1]
  simp only [insert_subset_iff,mem_union_left Z hc,true_and]

theorem pair_right (hYZ : Disjoint Y Z) (hc : c ∈ Z) (hN : c ∉ N) : pairW ρ Y Z (insert c N) =
    if N ⊆ Y ∪ Z then mix ρ Y.card Z.card (N ∩ Y).card ((N ∩ Z).card+1) else 0 := by
  unfold pairW
  rw [insert_inter_of_mem hc,insert_inter_of_notMem (disjoint_right.mp hYZ hc),
    card_insert_of_notMem fun e => hN (mem_inter.mp e).1]
  simp only [insert_subset_iff,mem_union_right Y hc,true_and]

theorem pair_out (hc : c ∉ Y ∪ Z) : pairW ρ Y Z (insert c N) = 0 :=
  if_neg fun h => hc (h (mem_insert_self _ _))

theorem pair_sum_new (hYZ : Disjoint Y Z) : ∑ c ∈ univ \ N, pairW ρ Y Z (insert c N) =
    if N ⊆ Y ∪ Z then
      ((Y.card-(N ∩ Y).card:ℕ):ℝ) * mix ρ Y.card Z.card ((N ∩ Y).card+1) (N ∩ Z).card +
      ((Z.card-(N ∩ Z).card:ℕ):ℝ) * mix ρ Y.card Z.card (N ∩ Y).card ((N ∩ Z).card+1) else 0 := by
  have h1 : ∑ c ∈ univ \ N, pairW ρ Y Z (insert c N) =
      ∑ c ∈ (Y \ N) ∪ (Z \ N), pairW ρ Y Z (insert c N) := by
    refine (sum_subset (fun c hc => ?_) fun c hc hn => pair_out fun e => hn ?_).symm
    · rcases mem_union.mp hc with h | h <;>
        exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp h).2⟩
    · have h2 := (mem_sdiff.mp hc).2
      rcases mem_union.mp e with h | h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h,h2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,h2⟩)
  rw [h1,sum_union (disjoint_of_subset_left sdiff_subset
    (disjoint_of_subset_right sdiff_subset hYZ)),
    sum_congr rfl fun c hc => pair_left hYZ (mem_sdiff.mp hc).1 (mem_sdiff.mp hc).2,
    sum_congr rfl fun c hc => pair_right hYZ (mem_sdiff.mp hc).1 (mem_sdiff.mp hc).2,
    sum_const,sum_const,card_sdiff,card_sdiff]
  split
  · simp only [nsmul_eq_mul]
  · simp

theorem pair_step (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hYZ : Disjoint Y Z) :
    ∑ c ∈ univ \ N, pairW ρ Y Z (insert c N) ≤ pairW ρ Y Z N := by
  rw [pair_sum_new hYZ]
  unfold pairW
  split
  · have h2 := mix_left_le h0 h1 Y.card Z.card (N ∩ Y).card (N ∩ Z).card
    have h3 := mix_right_le h0 h1 Y.card Z.card (N ∩ Y).card (N ∩ Z).card
    linarith
  · exact le_rfl

theorem pair_exact (hYZ : Disjoint Y Z) (hY : N.card < Y.card ∨ ρ = 0) (hZ : N.card < Z.card) :
    ∑ c ∈ univ \ N, pairW ρ Y Z (insert c N) = pairW ρ Y Z N := by
  rw [pair_sum_new hYZ]
  unfold pairW
  split
  · have h2 := mix_left (ρ:=ρ) (z:=Z.card) (s:=(N ∩ Z).card)
      (hY.imp_left (lt_of_le_of_lt (card_le_card (inter_subset_left (s₁:=N) (s₂:=Y)))))
    have h3 := mix_right (ρ:=ρ) (y:=Y.card) (t:=(N ∩ Y).card)
      (lt_of_le_of_lt (card_le_card (inter_subset_left (s₁:=N) (s₂:=Z))) hZ)
    linarith
  · rfl

/-- A single name of Z has a small chance. -/
theorem pair_single (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hYZ : Disjoint Y Z) (hc : c ∈ Z) (hN : c ∉ N)
    {d : ℕ} (hd : N.card ≤ d) (hdZ : d < Z.card) :
    pairW ρ Y Z (insert c N) ≤ 1/((Z.card:ℝ)-d) * pairW ρ Y Z N := by
  rw [pair_right hYZ hc hN]
  unfold pairW
  split
  · have h2 := mix_right_le h0 h1 Y.card Z.card (N ∩ Y).card (N ∩ Z).card
    have h3 : (N ∩ Z).card ≤ d := (card_le_card inter_subset_left).trans hd
    have h4 : (0:ℝ) < (Z.card:ℝ)-d := by
      have : (d:ℝ) < Z.card := by exact_mod_cast hdZ
      linarith
    have h5 : (Z.card:ℝ)-d ≤ ((Z.card-(N ∩ Z).card:ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : ((N ∩ Z).card:ℝ) ≤ d := by exact_mod_cast h3
      linarith
    have h6 := mix_nonneg h0 h1 Y.card Z.card (N ∩ Y).card (N ∩ Z).card
    have h7 := mix_nonneg h0 h1 Y.card Z.card (N ∩ Y).card ((N ∩ Z).card+1)
    rw [one_div,inv_mul_eq_div,le_div_iff₀ h4]
    calc _ = ((Z.card:ℝ)-d) * mix ρ Y.card Z.card (N ∩ Y).card ((N ∩ Z).card+1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 h7
      _ ≤ _ := h2
      _ ≤ _ := by nlinarith
  · simp

/-- All names come from Z. -/
def backW (Z N : Finset (Fin L)) : ℝ := pairW 0 ∅ Z N

theorem backW_nonneg (Z N : Finset (Fin L)) : 0 ≤ backW Z N :=
  pairW_nonneg le_rfl zero_le_one _ _ _

theorem backW_eq (Z N : Finset (Fin L)) :
    backW Z N = if N ⊆ Z then 1/falling Z.card N.card else 0 := by
  unfold backW pairW mix
  rw [empty_union]
  split
  · rename_i h
    rw [inter_eq_left.mpr h]; simp [falling]
  · rfl

/-- The distinguished name a is at a uniform place and the other names come from Z. -/
def markW (h : ℕ) (Z : Finset (Fin L)) (a : Fin L) (N : Finset (Fin L)) : ℝ :=
  if a ∈ N then 1/(h:ℝ) * backW Z (N.erase a) else ((h-N.card:ℕ):ℝ)/h * backW Z N

theorem markW_nonneg (h : ℕ) (Z : Finset (Fin L)) (a : Fin L) (N : Finset (Fin L)) :
    0 ≤ markW h Z a N := by
  have := backW_nonneg Z N
  have := backW_nonneg Z (N.erase a)
  unfold markW
  split <;> positivity

theorem markW_empty (hh : 0 < h) (Z : Finset (Fin L)) (a : Fin L) : markW h Z a ∅ = 1 := by
  have h1 : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  unfold markW backW
  simp [pairW_empty,h1]

theorem mark_sum_new (_hh : 0 < h) (ha : a ∉ Z) (hN : N.card < h) :
    ∑ c ∈ univ \ N, markW h Z a (insert c N) = if a ∈ N then
      1/(h:ℝ) * ∑ c ∈ univ \ N.erase a, backW Z (insert c (N.erase a)) else
      1/(h:ℝ) * backW Z N + ((h-N.card:ℕ)-1:ℝ)/h * ∑ c ∈ univ \ N, backW Z (insert c N) := by
  have hz (M : Finset (Fin L)) : backW Z (insert a M) = 0 := pair_out (by simpa using ha)
  split
  · rename_i haN
    have h1 : univ \ N.erase a = insert a (univ \ N) := by
      ext c; simp only [mem_sdiff,mem_univ,true_and,mem_erase,mem_insert]; tauto
    rw [h1,sum_insert (by simp [haN]),hz,zero_add,mul_sum]
    refine sum_congr rfl fun c hc => ?_
    have hca : c ≠ a := fun e => (mem_sdiff.mp hc).2 (e ▸ haN)
    unfold markW
    rw [if_pos (mem_insert_of_mem haN),erase_insert_of_ne hca]
  · rename_i haN
    have h1 : a ∈ univ \ N := mem_sdiff.mpr ⟨mem_univ _,haN⟩
    rw [← add_sum_erase _ _ h1,← add_sum_erase _ (fun c => backW Z (insert c N)) h1,hz,zero_add,mul_sum]
    congr 1
    · unfold markW
      rw [if_pos (mem_insert_self _ _),erase_insert haN]
    · refine sum_congr rfl fun c hc => ?_
      obtain ⟨hca,hc⟩ := mem_erase.mp hc
      have hcN := (mem_sdiff.mp hc).2
      unfold markW
      rw [if_neg fun e => (mem_insert.mp e).elim (fun e => hca e.symm) haN,
        card_insert_of_notMem hcN]
      congr 2
      rw [show h-N.card = (h-(N.card+1))+1 by omega]
      push_cast; ring

theorem mark_step (hh : 0 < h) (ha : a ∉ Z) (hN : N.card < h) :
    ∑ c ∈ univ \ N, markW h Z a (insert c N) ≤ markW h Z a N := by
  have h1 (M : Finset (Fin L)) : ∑ c ∈ univ \ M, backW Z (insert c M) ≤ backW Z M :=
    pair_step le_rfl zero_le_one (disjoint_empty_left _)
  have h2 : (1:ℝ) ≤ (h-N.card:ℕ) := by exact_mod_cast (by omega : 1 ≤ h-N.card)
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  rw [mark_sum_new hh ha hN]
  unfold markW
  split
  · exact mul_le_mul_of_nonneg_left (h1 _) (by positivity)
  · have h3 := mul_le_mul_of_nonneg_left (h1 N)
      (show 0 ≤ ((h-N.card:ℕ)-1:ℝ)/h from div_nonneg (by linarith) hh'.le)
    calc _ ≤ 1/(h:ℝ) * backW Z N + ((h-N.card:ℕ)-1:ℝ)/h * backW Z N := by linarith
      _ = _ := by ring

theorem mark_exact (hh : 0 < h) (ha : a ∉ Z) (hN : N.card < h) (hZ : h ≤ Z.card) :
    ∑ c ∈ univ \ N, markW h Z a (insert c N) = markW h Z a N := by
  have h1 (M : Finset (Fin L)) (hM : M.card < h) :
      ∑ c ∈ univ \ M, backW Z (insert c M) = backW Z M :=
    pair_exact (disjoint_empty_left _) (.inr rfl) (by omega)
  rw [mark_sum_new hh ha hN,h1 N hN,h1 _ ((card_erase_le).trans_lt hN)]
  unfold markW
  split
  · rfl
  · ring

theorem mark_single (ha : a ∉ Z) (hc : c ∈ Z) (hN : c ∉ N) {d : ℕ} (hd : N.card ≤ d)
    (hdZ : d < Z.card) : markW h Z a (insert c N) ≤ 1/((Z.card:ℝ)-d) * markW h Z a N := by
  have hca : c ≠ a := fun e => ha (e ▸ hc)
  have h1 (M : Finset (Fin L)) (hM : c ∉ M) (hMd : M.card ≤ d) :
      backW Z (insert c M) ≤ 1/((Z.card:ℝ)-d) * backW Z M :=
    pair_single le_rfl zero_le_one (disjoint_empty_left _) hc hM hMd hdZ
  unfold markW
  by_cases haN : a ∈ N
  · rw [if_pos (mem_insert_of_mem haN),if_pos haN,erase_insert_of_ne hca]
    calc _ ≤ 1/(h:ℝ) * (1/((Z.card:ℝ)-d) * backW Z (N.erase a)) :=
          mul_le_mul_of_nonneg_left (h1 _ (fun e => hN (mem_of_mem_erase e))
            (card_erase_le.trans hd)) (by positivity)
      _ = _ := by ring
  · rw [if_neg fun e => (mem_insert.mp e).elim (fun e => hca e.symm) haN,if_neg haN]
    have h2 : ((h-(insert c N).card:ℕ):ℝ)/h ≤ ((h-N.card:ℕ):ℝ)/h := by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast Nat.sub_le_sub_left (card_le_card (subset_insert _ _)) _
    calc _ ≤ ((h-N.card:ℕ):ℝ)/h * (1/((Z.card:ℝ)-d) * backW Z N) :=
          mul_le_mul h2 (h1 N hN hd) (backW_nonneg _ _) (by positivity)
      _ = _ := by ring

/-- Weight of the names seen when a is distinguished in A. -/
def veilW (p ρ : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (N : Finset (Fin L)) : ℝ :=
  (1-p) * pairW ρ (A.erase a) (univ \ A) N + p * markW h (univ \ A) a N

/-- Reference weight, in which no name of A is distinguished. -/
def evenW (p ρ : ℝ) (A : Finset (Fin L)) (N : Finset (Fin L)) : ℝ :=
  (1-p) * pairW ρ A (univ \ A) N + p * backW (univ \ A) N

/-- The parameters of the experiment. -/
structure Dilute (L K h : ℕ) (p ρ : ℝ) : Prop where
  pos : 0 < h
  small : h < K
  room : h + K ≤ L
  p0 : 0 ≤ p
  p1 : p ≤ 1
  r0 : 0 ≤ ρ
  r1 : ρ ≤ 1

variable {A : Finset (Fin L)}

theorem erase_disjoint : Disjoint (A.erase a) (univ \ A) :=
  disjoint_left.mpr fun _ hx hz => (mem_sdiff.mp hz).2 (mem_of_mem_erase hx)

theorem whole_disjoint : Disjoint A (univ \ A) := disjoint_sdiff

theorem ground_card (hA : A.card = K) : (univ \ A).card = L-K := by
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hA]

theorem veil_steady (hs : Dilute L K h p ρ) (ha : a ∈ A) : Steady h (veilW p ρ h A a) := by
  have h1 : 0 ≤ 1-p := by linarith [hs.p1]
  refine ⟨fun N => add_nonneg (mul_nonneg h1 (pairW_nonneg hs.r0 hs.r1 _ _ _))
    (mul_nonneg hs.p0 (markW_nonneg _ _ _ _)),fun N hN => ?_⟩
  unfold veilW
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (pair_step hs.r0 hs.r1 erase_disjoint) h1)
    (mul_le_mul_of_nonneg_left (mark_step hs.pos (fun e => (mem_sdiff.mp e).2 ha) hN) hs.p0)

theorem even_steady (hs : Dilute L K h p ρ) (A : Finset (Fin L)) : Steady h (evenW p ρ A) := by
  have h1 : 0 ≤ 1-p := by linarith [hs.p1]
  refine ⟨fun N => add_nonneg (mul_nonneg h1 (pairW_nonneg hs.r0 hs.r1 _ _ _))
    (mul_nonneg hs.p0 (backW_nonneg _ _)),fun N hN => ?_⟩
  unfold evenW
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (pair_step hs.r0 hs.r1 whole_disjoint) h1)
    (mul_le_mul_of_nonneg_left (pair_step le_rfl zero_le_one (disjoint_empty_left _)) hs.p0)

theorem veil_exact (hs : Dilute L K h p ρ) (hA : A.card = K) (ha : a ∈ A) (N : Finset (Fin L))
    (hN : N.card < h) : ∑ c ∈ univ \ N, veilW p ρ h A a (insert c N) = veilW p ρ h A a N := by
  have h1 := hs.small
  have h2 := hs.room
  unfold veilW
  rw [sum_add_distrib,← mul_sum,← mul_sum,pair_exact erase_disjoint
    (.inl (by rw [card_erase_of_mem ha,hA]; omega)) (by rw [ground_card hA]; omega),
    mark_exact hs.pos (fun e => (mem_sdiff.mp e).2 ha) hN (by rw [ground_card hA]; omega)]

theorem veil_empty (hs : Dilute L K h p ρ) (A : Finset (Fin L)) (a : Fin L) :
    veilW p ρ h A a ∅ = 1 := by
  unfold veilW; rw [pairW_empty,markW_empty hs.pos]; ring

theorem even_empty (p ρ : ℝ) (A : Finset (Fin L)) : evenW p ρ A ∅ = 1 := by
  unfold evenW backW; rw [pairW_empty,pairW_empty]; ring

/-- The law of one order. -/
def veilLaw (p ρ : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) : Perm (Fin L) → ℝ :=
  fillLaw h (veilW p ρ h A a)

theorem Dilute.le (hs : Dilute L K h p ρ) : h ≤ L := by have := hs.room; omega

theorem veilLaw_nonneg (hs : Dilute L K h p ρ) (ha : a ∈ A) (G : Perm (Fin L)) :
    0 ≤ veilLaw p ρ h A a G := fillLaw_nonneg hs.le (veil_steady hs ha).nonneg G

theorem veilLaw_total (hs : Dilute L K h p ρ) (hA : A.card = K) (ha : a ∈ A) :
    ∑ G, veilLaw p ρ h A a G = 1 :=
  fill_total hs.le (veil_exact hs hA ha) (veil_empty hs A a)

theorem pair_a (ha : a ∈ A) (haN : a ∈ N) : pairW ρ (A.erase a) (univ \ A) N = 0 :=
  if_neg fun h => by
    rcases mem_union.mp (h haN) with e | e
    · exact notMem_erase _ _ e
    · exact (mem_sdiff.mp e).2 ha

theorem veil_a (hs : Dilute L K h p ρ) (hA : A.card = K) (ha : a ∈ A) {i : Fin L} (hi : i.val < h) :
    (∑ G, veilLaw p ρ h A a G * if G i = a then 1 else 0) = p/h := by
  rw [veilLaw,fill_one hs.le (veil_exact hs hA ha) hi]
  unfold veilW markW backW
  rw [pair_a ha (mem_singleton_self a),if_pos (mem_singleton_self a)]
  simp [pairW_empty,div_eq_mul_inv]

theorem pair_single_value (hYZ : Disjoint Y Z) (c : Fin L) : pairW ρ Y Z {c} =
    if c ∈ Y then ρ/Y.card else if c ∈ Z then (1-ρ)/Z.card else 0 := by
  have h1 : ({c} : Finset (Fin L)) = insert c ∅ := rfl
  rw [h1]
  by_cases hY : c ∈ Y
  · rw [pair_left hYZ hY (notMem_empty _),if_pos (empty_subset _),if_pos hY]
    simp [mix,falling]
  · rw [if_neg hY]
    by_cases hZ : c ∈ Z
    · rw [pair_right hYZ hZ (notMem_empty _),if_pos (empty_subset _),if_pos hZ]
      simp [mix,falling]
    · rw [if_neg hZ,pair_out (by simp [hY,hZ])]

theorem mark_other (hca : c ≠ a) (hh : 0 < h) :
    markW h (univ \ A) a {c} ≤ if c ∈ A then 0 else 1/((univ \ A).card:ℝ) := by
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  unfold markW backW
  rw [if_neg (by simpa using hca.symm),pair_single_value (disjoint_empty_left _)]
  by_cases hc : c ∈ A
  · simp [hc]
  · simp only [notMem_empty,if_false,mem_sdiff,mem_univ,hc,not_false_iff,and_true,if_true,sub_zero,
      card_singleton]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one hh']
    exact_mod_cast Nat.sub_le _ _

theorem veil_other (hs : Dilute L K h p ρ) (hA : A.card = K) (ha : a ∈ A) {i : Fin L}
    (hi : i.val < h) (hca : c ≠ a) :
    (∑ G, veilLaw p ρ h A a G * if G i = c then 1 else 0) ≤ 1/((K:ℝ)-1) + 1/((L:ℝ)-K) := by
  have h2 := hs.small
  have h3 := hs.room
  have h4 := hs.pos
  have e1 : (0:ℝ) < (K:ℝ)-1 := by
    have : (2:ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
    linarith
  have e2 : (0:ℝ) < (L:ℝ)-K := by
    have : (K:ℝ)+1 ≤ L := by exact_mod_cast (by omega : K+1 ≤ L)
    linarith
  have hq : 0 ≤ 1-p := by linarith [hs.p1]
  have hr : 0 ≤ 1-ρ := by linarith [hs.r1]
  have e3 : ((K-1:ℕ):ℝ) = (K:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; simp
  have e4 : ((L-K:ℕ):ℝ) = (L:ℝ)-K := by rw [Nat.cast_sub (by omega)]
  rw [veilLaw,fill_one hs.le (veil_exact hs hA ha) hi]
  unfold veilW
  have h5 := mul_le_mul_of_nonneg_left (mark_other (A:=A) hca hs.pos) hs.p0
  rw [ground_card hA,e4] at h5
  rw [pair_single_value erase_disjoint,card_erase_of_mem ha,hA,ground_card hA,e3,e4]
  have t1 : 0 ≤ 1/((K:ℝ)-1) := by positivity
  have t2 : 0 ≤ 1/((L:ℝ)-K) := by positivity
  have t3 : ρ/((K:ℝ)-1) ≤ 1/((K:ℝ)-1) := div_le_div_of_nonneg_right hs.r1 e1.le
  have t4 : (1-ρ)/((L:ℝ)-K) ≤ 1/((L:ℝ)-K) := div_le_div_of_nonneg_right (by linarith [hs.r0]) e2.le
  by_cases hc : c ∈ A
  · have : c ∈ A.erase a := mem_erase.mpr ⟨hca,hc⟩
    simp only [this,hc,if_true,mul_zero] at h5 ⊢
    nlinarith [hs.p0]
  · have : c ∉ A.erase a := fun e => hc (mem_of_mem_erase e)
    simp only [this,hc,if_false,mem_sdiff,mem_univ,not_false_iff,and_true,if_true] at h5 ⊢
    nlinarith [hs.p0]

/-- The chance of another name at a place on a list with a. -/
theorem veil_both (hs : Dilute L K h p ρ) (hA : A.card = K) (ha : a ∈ A) {i : Fin L}
    (hi : i.val < h) (hca : c ≠ a) :
    (∑ G, veilLaw p ρ h A a G * if G i = c ∧ a ∈ lead h G then 1 else 0) ≤ p/((L:ℝ)-K) := by
  have h2 := hs.small
  have h3 := hs.room
  have e4 : ((L-K:ℕ):ℝ) = (L:ℝ)-K := by rw [Nat.cast_sub (by omega)]
  have h1 := fill_one hs.le (w:=markW h (univ \ A) a)
    (fun N hN => mark_exact hs.pos (fun e => (mem_sdiff.mp e).2 ha) hN
      (by rw [ground_card hA]; omega)) hi c
  have hm := markW_nonneg h (univ \ A) a
  calc _ ≤ ∑ G, p * (fillLaw h (markW h (univ \ A) a) G * if G i = c then 1 else 0) := by
        refine sum_le_sum fun G _ => ?_
        have h0 : 0 ≤ fillLaw h (markW h (univ \ A) a) G := fillLaw_nonneg hs.le hm G
        by_cases hG : G i = c ∧ a ∈ lead h G
        · rw [if_pos hG,if_pos hG.1,mul_one,mul_one]
          refine le_of_eq ?_
          unfold veilLaw fillLaw veilW
          rw [pair_a ha hG.2]; ring
        · rw [if_neg hG,mul_zero]
          refine mul_nonneg hs.p0 (mul_nonneg h0 ?_)
          split <;> norm_num
    _ = p * markW h (univ \ A) a {c} := by rw [← mul_sum,h1]
    _ ≤ p * (1/((L:ℝ)-K)) := by
        refine mul_le_mul_of_nonneg_left ((mark_other hca hs.pos).trans ?_) hs.p0
        rw [ground_card hA,e4]
        split
        · rw [← e4]; positivity
        · exact le_rfl
    _ = _ := by ring

theorem veil_rational {p ρ : ℚ} (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (G : Perm (Fin L)) :
    ∃ r : ℚ, (r:ℝ) = veilLaw (p:ℝ) (ρ:ℝ) h A a G := by
  let F := (Rat.castHom ℝ).fieldRange
  have hq (q : ℚ) : (q:ℝ) ∈ F := ⟨q,rfl⟩
  have hf (n k : ℕ) : falling n k ∈ F := natCast_mem F _
  have hmix (ρ : ℝ) (hρ : ρ ∈ F) (y z t s : ℕ) : mix ρ y z t s ∈ F :=
    div_mem (mul_mem (pow_mem hρ _) (pow_mem (sub_mem (one_mem F) hρ) _)) (mul_mem (hf _ _) (hf _ _))
  have hp (ρ : ℝ) (hρ : ρ ∈ F) (Y Z N : Finset (Fin L)) : pairW ρ Y Z N ∈ F := by
    unfold pairW; split
    · exact hmix ρ hρ _ _ _ _
    · exact zero_mem F
  have hm (N : Finset (Fin L)) : markW h (univ \ A) a N ∈ F := by
    unfold markW; split
    · exact mul_mem (div_mem (one_mem F) (natCast_mem F _)) (hp 0 (zero_mem F) _ _ _)
    · exact mul_mem (div_mem (natCast_mem F _) (natCast_mem F _)) (hp 0 (zero_mem F) _ _ _)
  have : veilLaw (p:ℝ) (ρ:ℝ) h A a G ∈ F :=
    div_mem (add_mem (mul_mem (sub_mem (one_mem F) (hq p)) (hp _ (hq ρ) _ _ _))
      (mul_mem (hq p) (hm _))) (div_mem (natCast_mem F _) (hf _ _))
  exact this

#print axioms JointRanks.Rare.veilLaw_total
#print axioms JointRanks.Rare.veil_both
#print axioms JointRanks.Rare.veil_rational
end JointRanks.Rare
