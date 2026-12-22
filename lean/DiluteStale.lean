import DiluteRatio

/-! Two exceptions along a reading procedure. Many hidden names are seen, or a
list with the distinguished name has two companions that occur elsewhere. Each
has a small chance, bounded by a potential that cannot increase along a read. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p ρ : ℝ}

theorem seen_within {hh : h ≤ L} {S : History T L} {R : Asked T (L+o)} (hS : Within hh S R)
    (j : Fin T) (hc : Consistent (cut h (S j))) : (seen h S j).card ≤ (R j).card := by
  unfold seen
  rw [hc.names_card]
  refine card_le_card_of_injOn (fun e => spots hh (.inl e.1))
    (fun e he => hS j e (mem_filter.mp he).1) ?_
  intro e he f hf hef
  exact hc.1 he hf (Sum.inl_injective ((spots hh).injective hef))

/-- Chances of the hidden set doubled and scaled back. -/
def tiltW (p ρ : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (N : Finset (Fin L)) : ℝ :=
  (1-p) * pairW (2*ρ/(1+ρ)) (A.erase a) (univ \ A) N + 2*p * markW h (univ \ A) a N

theorem tilt_steady (hs : Dilute L K h p ρ) {A : Finset (Fin L)} {a : Fin L} (ha : a ∈ A) :
    Steady h (tiltW p ρ h A a) := by
  have h1 : 0 ≤ 1-p := by linarith [hs.p1]
  have hp := hs.p0
  have hr := hs.r0
  have h2 : 0 ≤ 2*ρ/(1+ρ) := by positivity
  have h3 : 2*ρ/(1+ρ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [hs.r1]
  refine ⟨fun N => add_nonneg (mul_nonneg h1 (pairW_nonneg h2 h3 _ _ _))
    (mul_nonneg (by positivity) (markW_nonneg _ _ _ _)),fun N hN => ?_⟩
  unfold tiltW
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (pair_step h2 h3 erase_disjoint) h1)
    (mul_le_mul_of_nonneg_left (mark_step hs.pos (fun e => (mem_sdiff.mp e).2 ha) hN)
      (by positivity))

theorem tilt_le (hs : Dilute L K h p ρ) {A : Finset (Fin L)} {a : Fin L}
    (N : Finset (Fin L)) :
    2^(N ∩ A).card * veilW p ρ h A a N ≤ (1+ρ)^N.card * tiltW p ρ h A a N := by
  have h1 : 0 ≤ 1-p := by linarith [hs.p1]
  have hp := hs.p0
  have hr := hs.r0
  have hr' : (0:ℝ) < 1+ρ := by linarith
  have e1 : 2^(N ∩ A).card * pairW ρ (A.erase a) (univ \ A) N =
      (1+ρ)^N.card * pairW (2*ρ/(1+ρ)) (A.erase a) (univ \ A) N := by
    unfold pairW
    split
    · rename_i hN
      have i1 : N ∩ A.erase a = N ∩ A := by
        ext c; simp only [mem_inter,mem_erase]
        refine ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,fun hca => ?_,e.2⟩⟩
        rcases mem_union.mp (hN e.1) with g | g
        · exact (mem_erase.mp g).1 hca
        · exact (mem_sdiff.mp g).2 e.2
      have i2 : N.card = (N ∩ A).card + (N ∩ (univ \ A)).card := by
        rw [← card_union_of_disjoint (disjoint_of_subset_left inter_subset_right
          (disjoint_of_subset_right inter_subset_right whole_disjoint)),← inter_union_distrib_left,
          union_sdiff_of_subset (subset_univ _),inter_univ]
      rw [i1]
      rw [i2]
      unfold mix
      have i3 : 1-2*ρ/(1+ρ) = (1-ρ)/(1+ρ) := by field_simp; ring
      rw [i3,pow_add,div_pow,div_pow,mul_pow]
      field_simp
    · simp
  have e2 : 2^(N ∩ A).card * markW h (univ \ A) a N ≤ (1+ρ)^N.card * (2*markW h (univ \ A) a N) := by
    have hm := markW_nonneg h (univ \ A) a N
    by_cases h0 : markW h (univ \ A) a N = 0
    · simp [h0]
    have h2 : (N ∩ A).card ≤ 1 := by
      have h3 : N ∩ A ⊆ {a} := by
        intro c hc
        obtain ⟨hcN,hcA⟩ := mem_inter.mp hc
        by_contra hca
        have hca : c ≠ a := fun e => hca (mem_singleton.mpr e)
        apply h0
        unfold markW
        split
        · rw [backW_eq,if_neg fun e => ?_,mul_zero]
          exact (mem_sdiff.mp (e (mem_erase.mpr ⟨hca,hcN⟩))).2 hcA
        · rw [backW_eq,if_neg fun e => ?_,mul_zero]
          exact (mem_sdiff.mp (e hcN)).2 hcA
      exact (card_le_card h3).trans_eq (card_singleton a)
    have h3 : (2:ℝ)^(N ∩ A).card ≤ 2 := by
      calc (2:ℝ)^(N ∩ A).card ≤ 2^1 := pow_le_pow_right₀ (by norm_num) h2
        _ = 2 := pow_one _
    have h4 : 1 ≤ (1+ρ)^N.card := one_le_pow₀ (by linarith)
    calc _ ≤ 2*markW h (univ \ A) a N := mul_le_mul_of_nonneg_right h3 hm
      _ ≤ _ := le_mul_of_one_le_left (by positivity) h4
  unfold veilW tiltW
  calc _ = (1-p) * (2^(N ∩ A).card * pairW ρ (A.erase a) (univ \ A) N) +
        p * (2^(N ∩ A).card * markW h (univ \ A) a N) := by ring
    _ ≤ (1-p) * ((1+ρ)^N.card * pairW (2*ρ/(1+ρ)) (A.erase a) (univ \ A) N) +
        p * ((1+ρ)^N.card * (2*markW h (univ \ A) a N)) :=
      add_le_add (le_of_eq (by rw [e1])) (mul_le_mul_of_nonneg_left e2 hp)
    _ = _ := by ring

theorem tilt_empty (hs : Dilute L K h p ρ) (A : Finset (Fin L)) (a : Fin L) :
    tiltW p ρ h A a ∅ = 1+p := by
  unfold tiltW; rw [pairW_empty,markW_empty hs.pos]; ring

/-- Flat weight of a history when a is distinguished in A. -/
def veilFlat (p ρ : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (S : History T L) : ℝ :=
  flatWeight h (fun _ => veilW p ρ h A a) S

variable {limit : Asked T (L+o) → Prop} {d : ℕ}

theorem many_hidden (hs : Dilute L K h p ρ) (hclosed : Closed limit)
    (hd : ∀ R, limit R → ∀ j, (R j).card ≤ d) {A : Finset (Fin L)} {a : Fin L} (ha : a ∈ A) (x : ℕ)
    (t : Tree T (L+o)) (ht : t.legal limit fun _ => ∅) :
    fold hs.le (fun S _ => veilFlat p ρ h A a S *
      if ∑ j, (seen h S j ∩ A).card ≤ x then 0 else 1) t (fun _ => ∅) ≤
      (1/2)^(x+1) * (1+ρ)^(T*d) * (1+p)^T := by
  classical
  have hr := hs.r0
  have hw := tilt_steady hs ha
  have hv := (veil_steady hs ha).nonneg
  let U (S : History T L) : ℝ := flatWeight h (fun _ => tiltW p ρ h A a) S
  have hU0 (S) : 0 ≤ U S := flatWeight_nonneg (fun _ => hw.nonneg) S
  have h1 : fold hs.le (fun S _ => veilFlat p ρ h A a S *
      if ∑ j, (seen h S j ∩ A).card ≤ x then 0 else 1) t (fun _ => ∅) ≤
      fold hs.le (fun S _ => ((1/2)^(x+1) * (1+ρ)^(T*d)) * U S) t (fun _ => ∅) := by
    refine fold_mono (limit:=limit) (fun R S q hS hR _ => ?_) t _ _ ht (within_empty _)
    have hpos : 0 ≤ ((1/2:ℝ)^(x+1) * (1+ρ)^(T*d)) * U S := mul_nonneg (by positivity) (hU0 S)
    split
    · rw [mul_zero]; exact hpos
    · rename_i hx
      rw [mul_one]
      by_cases hc : ∀ j, Consistent (cut h (S j)) ∧ Consistent (deep h (S j))
      swap
      · push Not at hc
        obtain ⟨j,hj⟩ := hc
        rw [veilFlat,flatWeight_zero (j:=j) _ fun e => hj e.1 e.2]
        exact hpos
      have h2 : ∑ j, (seen h S j).card ≤ T*d := by
        refine (sum_le_sum fun j _ => (seen_within hS j (hc j).1).trans (hd R hR j)).trans_eq ?_
        simp
      have h3 : 2^(∑ j, (seen h S j ∩ A).card) * veilFlat p ρ h A a S ≤
          (1+ρ)^(∑ j, (seen h S j).card) * U S := by
        unfold veilFlat U flatWeight
        rw [← prod_pow_eq_pow_sum,← prod_pow_eq_pow_sum,← prod_mul_distrib,← prod_mul_distrib]
        refine prod_le_prod (fun j _ => mul_nonneg (by positivity) (flatRow_nonneg hv _))
          fun j _ => ?_
        unfold flatRow
        rw [if_pos (hc j),if_pos (hc j),mul_div_assoc',mul_div_assoc']
        exact div_le_div_of_nonneg_right (tilt_le hs _) (falling_nonneg _ _)
      have h4 : (2:ℝ)^(x+1) ≤ 2^(∑ j, (seen h S j ∩ A).card) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h5 : (1+ρ)^(∑ j, (seen h S j).card) ≤ (1+ρ)^(T*d) :=
        pow_le_pow_right₀ (by linarith) h2
      have h6 : 0 ≤ veilFlat p ρ h A a S := flatWeight_nonneg (fun _ => hv) S
      have h7 := (mul_le_mul_of_nonneg_right h4 h6).trans (h3.trans
        (mul_le_mul_of_nonneg_right h5 (hU0 S)))
      rw [one_div,inv_pow]
      rw [mul_assoc,inv_mul_eq_div,le_div_iff₀ (by positivity)]
      linarith
  refine h1.trans ?_
  rw [fold_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hL : 0 < L := by have := hs.pos; have := hs.le; omega
  refine (fold_super (limit:=limit) (U:=U) hL hclosed (fun R S q _ _ _ => le_rfl)
    (fun R S j i _ _ => flat_steady hs.le (fun _ => hw) S j i) t _ _ ht (within_empty _)).trans_eq ?_
  unfold U
  rw [flatWeight_empty,prod_congr rfl fun _ _ => tilt_empty hs A a]
  simp

/-- One read with a surcharge on a few names. -/
theorem surcharge {w : Finset (Fin L) → ℝ} {N B : Finset (Fin L)} {lam z b : ℝ}
    (hw : ∀ M, 0 ≤ w M) (hstep : ∑ c ∈ univ \ N, w (insert c N) ≤ w N) (hz : 0 ≤ z)
    (hl : 0 ≤ lam) (hB : ∀ c ∈ B, c ∉ N → w (insert c N) ≤ lam * w N) (hb : (B.card:ℝ) ≤ b)
    {φ : Fin L → ℝ} (hφ : ∀ c, φ c ≤ if c ∈ B then 1+z else 1) :
    ∑ c ∈ univ \ N, w (insert c N) * φ c ≤ (1+z*b*lam) * w N := by
  calc _ ≤ ∑ c ∈ univ \ N, (w (insert c N) + if c ∈ B then z*(lam*w N) else 0) := by
        refine sum_le_sum fun c hc => ?_
        refine (mul_le_mul_of_nonneg_left (hφ c) (hw _)).trans ?_
        split
        · rename_i hcB
          have := mul_le_mul_of_nonneg_left (hB c hcB (mem_sdiff.mp hc).2) hz
          linarith
        · linarith
    _ = ∑ c ∈ univ \ N, w (insert c N) + ∑ c ∈ univ \ N, if c ∈ B then z*(lam*w N) else 0 :=
        sum_add_distrib
    _ ≤ w N + b*(z*(lam*w N)) := by
        have h0 : 0 ≤ z*(lam*w N) := mul_nonneg hz (mul_nonneg hl (hw N))
        refine add_le_add hstep ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) h0
        exact_mod_cast card_le_card fun c hc => (mem_filter.mp hc).2
    _ = _ := by ring

theorem veil_single (hs : Dilute L K h p ρ) {A N : Finset (Fin L)} (hA : A.card = K) {a c : Fin L}
    (ha : a ∈ A) (hc : c ∉ A) (hN : c ∉ N) (hd : N.card ≤ d) (hdL : d < L-K) :
    veilW p ρ h A a (insert c N) ≤ 1/(((L-K:ℕ):ℝ)-d) * veilW p ρ h A a N := by
  have h1 : 0 ≤ 1-p := by linarith [hs.p1]
  have hcZ : c ∈ univ \ A := mem_sdiff.mpr ⟨mem_univ _,hc⟩
  have hZ := ground_card hA
  have h2 := pair_single hs.r0 hs.r1 (erase_disjoint (a:=a)) hcZ hN hd (by rw [hZ]; exact hdL)
  have h3 := mark_single (h:=h) (a:=a) (fun e => (mem_sdiff.mp e).2 ha) hcZ hN hd
    (by rw [hZ]; exact hdL)
  rw [hZ] at h2 h3
  unfold veilW
  have h4 := mul_le_mul_of_nonneg_left h2 h1
  have h5 := mul_le_mul_of_nonneg_left h3 hs.p0
  linarith

/-- Background companions on list j that occur on another list. -/
def matched (A : Finset (Fin L)) (j : Fin T) (N : Fin T → Finset (Fin L)) : Finset (Fin L) :=
  (N j \ A) ∩ (univ.erase j).biUnion N

theorem matched_self (A : Finset (Fin L)) (j : Fin T) (N : Fin T → Finset (Fin L)) (c : Fin L) :
    (matched A j (Function.update N j (insert c (N j)))).card ≤
      (matched A j N).card + if c ∈ (univ.erase j).biUnion N \ A then 1 else 0 := by
  have h1 : (univ.erase j).biUnion (Function.update N j (insert c (N j))) =
      (univ.erase j).biUnion N := by
    refine biUnion_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  unfold matched
  rw [h1,Function.update_self]
  split
  · refine (card_le_card (t:=insert c ((N j \ A) ∩ (univ.erase j).biUnion N)) fun x hx => ?_).trans
      (card_insert_le _ _)
    simp only [mem_inter,mem_sdiff,mem_insert] at hx ⊢
    tauto
  · rename_i hc
    refine card_le_card fun x hx => ?_
    simp only [mem_inter,mem_sdiff,mem_insert] at hx hc ⊢
    refine ⟨⟨hx.1.1.resolve_left fun e => hc ?_,hx.1.2⟩,hx.2⟩
    rw [← e]; exact ⟨hx.2,hx.1.2⟩

theorem matched_other (A : Finset (Fin L)) {j i : Fin T} (hij : i ≠ j)
    (N : Fin T → Finset (Fin L)) (c : Fin L) :
    (matched A j (Function.update N i (insert c (N i)))).card ≤
      (matched A j N).card + if c ∈ N j \ A then 1 else 0 := by
  unfold matched
  rw [Function.update_of_ne hij.symm]
  have h1 : (univ.erase j).biUnion (Function.update N i (insert c (N i))) ⊆
      insert c ((univ.erase j).biUnion N) := by
    intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    by_cases hki : k = i
    · subst hki
      rw [Function.update_self] at hx
      rcases mem_insert.mp hx with e | e
      · exact mem_insert.mpr (.inl e)
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,hk,e⟩)
    · rw [Function.update_of_ne hki] at hx
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,hk,hx⟩)
  split
  · refine (card_le_card (t:=insert c ((N j \ A) ∩ (univ.erase j).biUnion N)) fun x hx => ?_).trans
      (card_insert_le _ _)
    obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    rcases mem_insert.mp (h1 hx2) with e | e
    · exact mem_insert.mpr (.inl e)
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hx1,e⟩)
  · rename_i hc
    refine card_le_card fun x hx => ?_
    obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    rcases mem_insert.mp (h1 hx2) with e | e
    · exact absurd (e ▸ hx1) hc
    · exact mem_inter.mpr ⟨hx1,e⟩

#print axioms JointRanks.Rare.many_hidden
#print axioms JointRanks.Rare.matched_other
end JointRanks.Rare
