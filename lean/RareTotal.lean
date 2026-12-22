import RareLaw
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fintype

/-! Total masses and single entries of the row law, and its density with
respect to complete orders. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv
variable {L K h : ℕ} {p : ℝ}

/-- Some order puts exactly the names of Y in the first h places. -/
theorem exists_prefix (hh : h ≤ L) {Y : Finset (Fin L)} (hY : Y.card = h) :
    ∃ G : Perm (Fin L), ∀ i : Fin L, i.val < h ↔ G i ∈ Y := by
  have hc : (top L h).card = Y.card := by rw [top_card hh,hY]
  let e := Finset.equivOfCardEq hc
  refine ⟨e.extendSubtype,fun i => ?_⟩
  constructor
  · intro hi
    have : i ∈ top L h := mem_filter.mpr ⟨mem_univ _,hi⟩
    exact extendSubtype_mem e i this
  · intro hi
    by_contra hn
    have : i ∉ top L h := fun h => hn (mem_filter.mp h).2
    exact extendSubtype_not_mem e i this hi

theorem onlyIn_nonempty (hh : h ≤ L) {Y : Finset (Fin L)} (hY : h ≤ Y.card) :
    (onlyIn h Y).Nonempty := by
  obtain ⟨Z,hZ,hc⟩ := exists_subset_card_eq hY
  obtain ⟨G,hG⟩ := exists_prefix hh hc
  exact ⟨G,mem_filter.mpr ⟨mem_univ _,fun i hi => hZ ((hG i).mp hi)⟩⟩

theorem markedIn_nonempty (h0 : 0 < h) (hh : h ≤ L) {A : Finset (Fin L)} {a : Fin L}
    (ha : a ∈ A) (hA : h + A.card ≤ L + 1) : (markedIn h A a).Nonempty := by
  have hc : h - 1 ≤ (univ \ A).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; omega
  obtain ⟨Z,hZ,hc⟩ := exists_subset_card_eq hc
  have haZ : a ∉ Z := fun h => (mem_sdiff.mp (hZ h)).2 ha
  obtain ⟨G,hG⟩ := exists_prefix hh (Y:=insert a Z) (by rw [card_insert_of_notMem haZ]; omega)
  refine ⟨G,mem_filter.mpr ⟨mem_univ _,G.symm a,?_,G.apply_symm_apply a,fun j hj hne => ?_⟩⟩
  · rw [hG,G.apply_symm_apply]; exact mem_insert_self _ _
  · rcases mem_insert.mp ((hG j).mp hj) with e | e
    · exact absurd (by rw [← e,G.symm_apply_apply]) hne
    · exact (mem_sdiff.mp (hZ e)).2

/-- The parameters of the experiment. -/
structure Sizes (L K h : ℕ) (p : ℝ) : Prop where
  pos : 0 < h
  small : h < K
  room : h + K ≤ L
  p0 : 0 ≤ p
  p1 : p ≤ 1

variable (hs : Sizes L K h p) {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L} (ha : a ∈ A)

include hs hA ha in
theorem rowLaw_total : ∑ G, rowLaw p h A a G = 1 := by
  have h1 := law_count p h A a ∅
  have hm (G : Perm (Fin L)) : matches_ ∅ G := fun e he => absurd he (notMem_empty e)
  have hc (F : Finset (Perm (Fin L))) : count F ∅ = F.card := by
    unfold count; rw [filter_true_of_mem fun G _ => hm G]
  simp only [hm,if_true,mul_one,hc] at h1
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  have n1 : ((onlyIn h (A.erase a)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (card_pos.mpr (onlyIn_nonempty (by omega) (by rw [card_erase_of_mem ha,hA]; omega))).ne'
  have n2 : ((markedIn h A a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (card_pos.mpr (markedIn_nonempty hs.pos (by omega) ha (by omega))).ne'
  rw [h1,div_mul_cancel₀ _ n1,div_mul_cancel₀ _ n2]
  ring

include hs hA ha in
/-- The distinguished name is at each of the first h places with chance p/h. -/
theorem chance_a {i : Fin L} (hi : i.val < h) :
    (∑ G, rowLaw p h A a G * if G i = a then 1 else 0) = p/h := by
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  have hh : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.pos.ne'
  have n2 : ((markedIn h A a).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (card_pos.mpr (markedIn_nonempty hs.pos (by omega) ha (by omega))).ne'
  have h1 := law_count p h A a {(i,a)}
  have hm (G : Perm (Fin L)) : matches_ {(i,a)} G ↔ G i = a := by simp [matches_]
  simp only [hm] at h1
  have z1 : count (onlyIn h (A.erase a)) {(i,a)} = 0 :=
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun G hG hm' => by
      have := (mem_filter.mp hG).2 i hi
      rw [(hm G).mp hm'] at this
      exact notMem_erase _ _ this)
  have z2 : h * count (markedIn h A a) {(i,a)} = (markedIn h A a).card := by
    have e1 := count_split_places (F:=markedIn h A a) ∅ a (top L h)
    have e2 : ((markedIn h A a).filter (matches_ ∅)).filter (fun G => G⁻¹ a ∈ top L h) =
        markedIn h A a := by
      rw [filter_filter,filter_true_of_mem]
      intro G hG
      obtain ⟨j,hj,hja,_⟩ := (mem_filter.mp hG).2
      refine ⟨fun e he => absurd he (notMem_empty e),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      have : G⁻¹ a = j := by rw [← hja]; exact G.symm_apply_apply j
      rwa [this]
    rw [e2] at e1
    rw [← e1]
    have e3 : ∀ j ∈ top L h, count (markedIn h A a) (insert (j,a) ∅) =
        count (markedIn h A a) {(i,a)} := fun j hj =>
      le_antisymm (count_place_le (S:=∅) (markedIn_top A a) hj (mem_filter.mpr ⟨mem_univ _,hi⟩)
        (by simp [places]) (by simp [places]))
        (count_place_le (S:=∅) (markedIn_top A a) (mem_filter.mpr ⟨mem_univ _,hi⟩) hj
        (by simp [places]) (by simp [places]))
    rw [sum_congr rfl e3,sum_const,top_card (by omega),smul_eq_mul]
  rw [h1,z1,Nat.cast_zero,mul_zero,zero_add,div_mul_eq_mul_div,div_eq_div_iff n2 hh]
  have := congrArg (Nat.cast : ℕ → ℝ) z2
  push_cast at this
  linear_combination p * this

include hs hA ha in
theorem chance_other {i c : Fin L} (hi : i.val < h) (hca : c ≠ a) :
    (∑ G, rowLaw p h A a G * if G i = c then 1 else 0) ≤
      if c ∈ A then (1-p)/((K:ℝ)-1) else p/((L:ℝ)-K) := by
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  have h1 := row_bound hs.p0 hs.p1 hs.pos (by omega) hA ha {(i,c)}
  have hm (G : Perm (Fin L)) : matches_ {(i,c)} G ↔ G i = c := by simp [matches_]
  have hcut : cut h {(i,c)} = {(i,c)} := by simp [cut,filter_singleton,hi]
  have hdeep : deep h {(i,c)} = ∅ := by simp [deep,filter_singleton,hi]
  have hn : names {(i,c)} = {c} := by simp [names]
  simp only [hm,hcut,hdeep,hn,card_empty] at h1
  refine h1.trans (le_of_eq ?_)
  have f0 (n : ℕ) : falling n 0 = 1 := by simp [falling]
  have f1 (n : ℕ) : falling n 1 = n := by simp [falling]
  rw [f0,div_one]
  unfold seenRow
  simp only [card_singleton,f1,singleton_subset_iff,mem_singleton,hca.symm,not_false_iff,and_true,
    disjoint_singleton_left,false_and,if_false,add_zero,Fintype.card_fin]
  have e1 : ((K-1 : ℕ):ℝ) = (K:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; simp
  have e2 : ((L-K : ℕ):ℝ) = (L:ℝ)-K := by rw [Nat.cast_sub (by omega)]
  rw [e1,e2]
  by_cases hc : c ∈ A <;> simp [hc]

def lead (h : ℕ) (G : Perm (Fin L)) : Finset (Fin L) := (top L h).image G

def graph (h : ℕ) (G : Perm (Fin L)) : Entries (Fin L) := (top L h).image fun i => (i,G i)

theorem lead_card (hh : h ≤ L) (G : Perm (Fin L)) : (lead h G).card = h := by
  rw [lead,card_image_of_injective _ G.injective,top_card hh]

theorem names_graph (G : Perm (Fin L)) : names (graph h G) = lead h G := by
  unfold names graph lead
  rw [image_image]
  rfl

theorem matches_graph (G G' : Perm (Fin L)) :
    matches_ (graph h G) G' ↔ ∀ i : Fin L, i.val < h → G' i = G i := by
  simp [matches_,graph,top]

def tail (L h : ℕ) : ℝ := (Fintype.card (Perm (Fin L)) : ℝ) / falling L h

theorem tail_pos (hh : h ≤ L) : 0 < tail L h :=
  div_pos (Nat.cast_pos.mpr Fintype.card_pos) (falling_pos hh)

theorem graph_consistent (G : Perm (Fin L)) : Consistent (graph h G) :=
  matches_consistent (G:=G) ((matches_graph G G).mpr fun _ _ => rfl)

theorem graph_card (hh : h ≤ L) (G : Perm (Fin L)) : (graph h G).card = h := by
  rw [← (graph_consistent G).names_card,names_graph,lead_card hh]

theorem graph_count (hh : h ≤ L) (G : Perm (Fin L)) :
    (count univ (graph h G) : ℝ) = tail L h := by
  have h1 := count_names_eq (F:=(univ : Finset (Perm (Fin L)))) (Y:=univ)
    (fun _ _ _ _ _ _ => mem_univ _) (graph h G) (graph_consistent G) (subset_univ _)
    fun _ _ _ _ => mem_univ _
  rw [graph_card hh,card_univ,card_univ,Fintype.card_fin] at h1
  unfold tail
  rw [eq_div_iff (falling_pos hh).ne',mul_comm]
  unfold falling
  exact_mod_cast h1

theorem onlyIn_graph {G G' : Perm (Fin L)} (hG : ∀ i : Fin L, i.val < h → G' i = G i)
    (Y : Finset (Fin L)) : G' ∈ onlyIn h Y ↔ G ∈ onlyIn h Y := by
  simp only [onlyIn,mem_filter,mem_univ,true_and]
  exact forall_congr' fun i => forall_congr' fun hi => by rw [hG i hi]

theorem markedIn_graph {G G' : Perm (Fin L)} (hG : ∀ i : Fin L, i.val < h → G' i = G i)
    (A : Finset (Fin L)) (a : Fin L) : G' ∈ markedIn h A a ↔ G ∈ markedIn h A a := by
  simp only [markedIn,mem_filter,mem_univ,true_and]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [hG i hi]
  exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj => by rw [hG j hj]

include hs hA ha in
/-- Density of a complete order. -/
theorem rowLaw_le (G : Perm (Fin L)) :
    rowLaw p h A a G ≤ seenRow p h K A a (lead h G) / tail L h := by
  have hp2 := hs.small
  have hp3 := hs.room
  have hhL : h ≤ L := by omega
  have h1 := row_bound hs.p0 hs.p1 hs.pos hhL hA ha (graph h G)
  have hcut : cut h (graph h G) = graph h G := filter_true_of_mem fun e he => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hi).2
  have hdeep : deep h (graph h G) = ∅ := filter_eq_empty_iff.mpr fun e he => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact not_not.mpr (mem_filter.mp hi).2
  have f0 (n : ℕ) : falling n 0 = 1 := by simp [falling]
  rw [hcut,hdeep,card_empty,f0,div_one,names_graph] at h1
  rw [le_div_iff₀ (tail_pos hhL)]
  refine le_trans (le_of_eq ?_) h1
  rw [← graph_count hhL G]
  unfold count
  rw [mul_comm,← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun G' _ => ?_
  split
  · rename_i hm
    have hm := (matches_graph G G').mp hm
    rw [mul_one]
    unfold rowLaw
    simp only [onlyIn_graph hm,markedIn_graph hm]
  · rw [mul_zero]

theorem onlyIn_card (hh : h ≤ L) {Y : Finset (Fin L)} (hY : (onlyIn h Y).Nonempty) :
    ((onlyIn h Y).card : ℝ) = falling Y.card h * tail L h := by
  obtain ⟨G,hG⟩ := hY
  have h1 := count_names_eq (onlyIn_free h Y) (graph h G) (graph_consistent G)
    (by
      rw [names_graph]
      intro c hc
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hc
      exact (mem_filter.mp hG).2 i (mem_filter.mp hi).2)
    (fun i hi G' hG' => by
      obtain ⟨c,hc⟩ := mem_places.mp hi
      obtain ⟨j,hj,he⟩ := mem_image.mp hc
      have : i = j := (congrArg Prod.fst he).symm
      exact (mem_filter.mp hG').2 i (this ▸ (mem_filter.mp hj).2))
  have h2 : count (onlyIn h Y) (graph h G) = count univ (graph h G) := by
    unfold count
    congr 1
    ext G'
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun e => e.2,fun e => ⟨(onlyIn_graph ((matches_graph G G').mp e) Y).mpr hG,e⟩⟩
  rw [graph_card hh,h2] at h1
  rw [← graph_count hh G]
  unfold falling
  exact_mod_cast h1.symm

theorem lead_subset (G : Perm (Fin L)) (Y : Finset (Fin L)) : lead h G ⊆ Y ↔ G ∈ onlyIn h Y := by
  simp [lead,top,onlyIn,image_subset_iff]

theorem lead_mass (hh : h ≤ L) (Y : Finset (Fin L)) {q : ℝ} (hq : 0 ≤ q) :
    ∑ G : Perm (Fin L), (if lead h G ⊆ Y then q/falling Y.card h else 0)/tail L h ≤ q := by
  rw [← sum_div]
  simp only [lead_subset]
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]
  rcases (onlyIn h Y).eq_empty_or_nonempty with he | he
  · rw [he]; simpa using hq
  · rw [onlyIn_card hh he]
    have ht := (tail_pos hh).ne'
    by_cases h0 : falling Y.card h = 0
    · rw [h0]; simpa using hq
    · exact le_of_eq (by field_simp)

/-- The reference law on complete orders has total mass at most one. -/
theorem plain_total (hp : 0 ≤ p) (hp1 : p ≤ 1) (hh : h ≤ L) (hA : A.card = K) :
    ∑ G : Perm (Fin L), plainRow p K A (lead h G) / tail L h ≤ 1 := by
  have h1 := lead_mass hh A (show 0 ≤ 1-p by linarith)
  have h2 := lead_mass hh (univ \ A) hp
  have hc : (univ \ A).card = L - K := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,hA]
  have hd (G : Perm (Fin L)) : lead h G ⊆ univ \ A ↔ Disjoint (lead h G) A := by
    rw [subset_sdiff]; simp
  rw [hc] at h2
  rw [hA] at h1
  simp only [hd] at h2
  unfold plainRow
  simp only [lead_card hh,Fintype.card_fin,add_div,sum_add_distrib]
  linarith

#print axioms JointRanks.Rare.rowLaw_total
#print axioms JointRanks.Rare.chance_a
#print axioms JointRanks.Rare.chance_other
#print axioms JointRanks.Rare.rowLaw_le
#print axioms JointRanks.Rare.plain_total
end JointRanks.Rare
