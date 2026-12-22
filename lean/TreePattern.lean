import TreeCompare

/-! A reading procedure must find the distinguished name and also a companion
that repeats on another draw. Each of the two events has a small chance at every
read. A potential that counts the remaining reads bounds the chance of both. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p : ℝ}

theorem chance_split (ρ : Perm (Fin L) → ℝ) (E : Entries (Fin L)) (i : Fin L) :
    ∑ c, chance ρ (insert (i,c) E) = chance ρ E := by
  unfold chance
  rw [sum_comm]
  refine sum_congr rfl fun G _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [matches_insert]
  by_cases hm : matches_ E G <;> simp [hm]

variable (J : Finset (Fin T)) (A : Finset (Fin L)) (a : Fin L)

def Found (h : ℕ) (S : History T L) : Prop := ∃ j ∈ J, a ∈ seen h S j

def Matched (h : ℕ) (S : History T L) : Prop :=
  ∃ j ∈ J, ∃ k ∈ J, j ≠ k ∧ ∃ c, c ∉ A ∧ c ∈ seen h S j ∧ c ∈ seen h S k

open Classical in
def level (f m : Prop) (r e₁ e₂ : ℝ) : ℝ :=
  if f then if m then 1 else r*e₂ else if m then r*e₁ else r^2*(e₁*e₂)

theorem level_nonneg (f m : Prop) {r e₁ e₂ : ℝ} (hr : 0 ≤ r) (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂) :
    0 ≤ level f m r e₁ e₂ := by
  unfold level
  split <;> split <;> positivity

theorem level_mono (f m : Prop) {r s e₁ e₂ : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (h1 : 0 ≤ e₁)
    (h2 : 0 ≤ e₂) : level f m r e₁ e₂ ≤ level f m s e₁ e₂ := by
  unfold level
  split <;> split <;> first | exact le_rfl | gcongr

open Classical in
theorem level_step (f m : Prop) {r e₁ e₂ : ℝ} (_hr : 1 ≤ r) (h1 : 0 ≤ e₁) (h2 : 0 ≤ e₂) :
    level f m (r-1) e₁ e₂ + (if f then 0 else e₁*level True m (r-1) e₁ e₂) +
      (if m then 0 else e₂*level f True (r-1) e₁ e₂) ≤ level f m r e₁ e₂ := by
  have h3 : 0 ≤ e₁*e₂ := mul_nonneg h1 h2
  by_cases hf : f <;> by_cases hm : m <;> simp only [level,hf,hm,if_true,if_false]
  · linarith
  · linarith
  · linarith
  · nlinarith

/-- Sum of the numbers of entries on the rows in J. -/
def spent (S : History T L) : ℕ := ∑ j ∈ J, (S j).card

variable {J A a}

theorem seen_grow {S : History T L} {j k : Fin T} {i c : Fin L} :
    seen h (grow S j i c) k = if k = j ∧ i.val < h then insert c (seen h S k) else seen h S k := by
  unfold seen
  by_cases hk : k = j
  · subst hk
    rw [grow,Function.update_self,cut_insert]
    by_cases hi : i.val < h <;> simp [hi,names]
  · rw [grow,Function.update_of_ne hk]; simp [hk]

theorem spent_grow {S : History T L} {j : Fin T} (hj : j ∈ J) {i c : Fin L} (hi : (i,c) ∉ S j) :
    spent J (grow S j i c) = spent J S + 1 := by
  unfold spent
  rw [← add_sum_erase _ _ hj,← add_sum_erase J (fun j => (S j).card) hj]
  rw [grow,Function.update_self,card_insert_of_notMem hi]
  rw [sum_congr rfl fun k hk => by rw [Function.update_of_ne (mem_erase.mp hk).1]]
  ring

theorem spent_other {S : History T L} {j : Fin T} (hj : j ∉ J) {i c : Fin L} :
    spent J (grow S j i c) = spent J S := by
  unfold spent
  exact sum_congr rfl fun k hk => by
    rw [grow,Function.update_of_ne fun e => hj (by rw [← e]; exact hk)]

open Classical in
theorem pattern_step (ha : a ∈ A) {ρ : Fin T → Perm (Fin L) → ℝ} (h0 : ∀ j G, 0 ≤ ρ j G)
    {N : ℕ} {e₁ e₂ : ℝ} (he1 : 0 ≤ e₁) (he2 : 0 ≤ e₂)
    (hfind : ∀ j ∈ J, ∀ E : Entries (Fin L), E.card ≤ N → ∀ i : Fin L, i.val < h → i ∉ places E →
      chance (ρ j) (insert (i,a) E) ≤ e₁ * chance (ρ j) E)
    (hmatch : ∀ j ∈ J, ∀ E : Entries (Fin L), E.card ≤ N → ∀ i : Fin L, i.val < h →
      ∀ c, c ∉ A → c ∉ names E → chance (ρ j) (insert (i,c) E) ≤ e₂ * chance (ρ j) E)
    (S : History T L) (j : Fin T) (i : Fin L)
    (hN : j ∈ J → (∀ k, Consistent (S k)) → i ∉ places (S j) → spent J S + 1 ≤ N) :
    ∑ c, (∏ k, chance (ρ k) (grow S j i c k)) *
        level (Found J a h (grow S j i c)) (Matched J A h (grow S j i c))
          ((N:ℝ)-spent J (grow S j i c)) e₁ (N*e₂) ≤
      (∏ k, chance (ρ k) (S k)) *
        level (Found J a h S) (Matched J A h S) ((N:ℝ)-spent J S) e₁ (N*e₂) := by
  have hch (k E) : 0 ≤ chance (ρ k) E := chance_nonneg (h0 k) E
  set rest := ∏ k ∈ univ.erase j, chance (ρ k) (S k)
  have hrest : 0 ≤ rest := prod_nonneg fun k _ => hch k _
  have hw : ∏ k, chance (ρ k) (S k) = chance (ρ j) (S j) * rest :=
    (mul_prod_erase _ _ (mem_univ j)).symm
  simp only [grow_prod fun k => chance (ρ k)]
  -- inconsistent histories have weight zero
  by_cases hc : ∀ k, Consistent (S k)
  swap
  · push Not at hc
    obtain ⟨k,hk⟩ := hc
    have h1 : ∏ k, chance (ρ k) (S k) = 0 := prod_eq_zero (mem_univ k) (chance_inconsistent _ hk)
    rw [h1,zero_mul]
    refine le_of_eq (sum_eq_zero fun c _ => ?_)
    by_cases hkj : k = j
    · subst hkj
      rw [chance_inconsistent _ fun hi => hk (hi.subset (subset_insert _ _)),zero_mul,zero_mul]
    · rw [show ∏ k ∈ univ.erase j, chance (ρ k) (S k) = 0 from
        prod_eq_zero (mem_erase.mpr ⟨hkj,mem_univ k⟩) (chance_inconsistent _ hk),mul_zero,zero_mul]
  rw [hw]
  set f := Found J a h S
  set m := Matched J A h S
  set r : ℝ := (N:ℝ)-spent J S
  by_cases hi : ∃ d, (i,d) ∈ S j
  · -- a repeated question
    obtain ⟨d,hd⟩ := hi
    have hg : grow S j i d = S := by
      funext k
      by_cases hk : k = j
      · subst hk; rw [grow,Function.update_self,insert_eq_of_mem hd]
      · rw [grow,Function.update_of_ne hk]
    rw [sum_eq_single d]
    · rw [hg,insert_eq_of_mem hd]
    · intro c _ hcd
      rw [chance_inconsistent _ fun hc => hcd ?_,zero_mul,zero_mul]
      exact congrArg Prod.snd (hc.1 (mem_coe.mpr (mem_insert_self (i,c) _))
        (mem_coe.mpr (mem_insert_of_mem hd)) rfl)
    · simp
  have hiS (c) : (i,c) ∉ S j := fun h => hi ⟨c,h⟩
  have hip : i ∉ places (S j) := fun h => hi (mem_places.mp h)
  -- a common bound for every answer gives the claim
  have common {v : ℝ} (hv : ∀ c, level (Found J a h (grow S j i c)) (Matched J A h (grow S j i c))
      ((N:ℝ)-spent J (grow S j i c)) e₁ (N*e₂) ≤ v) (hvr : v ≤ level f m r e₁ (N*e₂)) :
      ∑ c, chance (ρ j) (insert (i,c) (S j)) * rest *
        level (Found J a h (grow S j i c)) (Matched J A h (grow S j i c))
          ((N:ℝ)-spent J (grow S j i c)) e₁ (N*e₂) ≤
        chance (ρ j) (S j) * rest * level f m r e₁ (N*e₂) := by
    calc _ ≤ ∑ c, chance (ρ j) (insert (i,c) (S j)) * rest * v :=
          sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hv c) (mul_nonneg (hch _ _) hrest)
      _ = chance (ρ j) (S j) * rest * v := by rw [← sum_mul,← sum_mul,chance_split]
      _ ≤ _ := mul_le_mul_of_nonneg_left hvr (mul_nonneg (hch _ _) hrest)
  have hNe : 0 ≤ (N:ℝ)*e₂ := by positivity
  by_cases hj : j ∈ J
  swap
  · have hs (k) (hk : k ∈ J) (c) : seen h (grow S j i c) k = seen h S k := by
      rw [seen_grow,if_neg fun e => hj (by rw [← e.1]; exact hk)]
    refine common (v:=level f m r e₁ (N*e₂)) (fun c => le_of_eq ?_) le_rfl
    have h1 : Found J a h (grow S j i c) = f := propext <| by
      unfold f Found
      exact exists_congr fun k => and_congr_right fun hk => by rw [hs k hk]
    have h2 : Matched J A h (grow S j i c) = m := propext <| by
      unfold m Matched
      exact exists_congr fun k => and_congr_right fun hk => exists_congr fun l =>
        and_congr_right fun hl => by rw [hs k hk,hs l hl]
    rw [h1,h2,spent_other hj]
  have hN := hN hj hc hip
  have hr : 1 ≤ r := by
    have : ((spent J S + 1 : ℕ):ℝ) ≤ N := by exact_mod_cast hN
    unfold r; push_cast at this; linarith
  have hsp (c) : (N:ℝ)-spent J (grow S j i c) = r-1 := by
    rw [spent_grow hj (hiS c)]; unfold r; push_cast; ring
  have hEc (k) (hk : k ∈ J) : (S k).card ≤ N :=
    ((single_le_sum (f:=fun k => (S k).card) (fun _ _ => Nat.zero_le _) hk).trans
      (Nat.le_succ _)).trans hN
  by_cases hih : i.val < h
  swap
  · have hs (k) (c) : seen h (grow S j i c) k = seen h S k := by
      rw [seen_grow,if_neg fun e => hih e.2]
    refine common (v:=level f m (r-1) e₁ (N*e₂)) (fun c => le_of_eq ?_)
      (level_mono f m (by linarith) (by linarith) he1 hNe)
    rw [hsp]
    simp only [Found,Matched,hs]
    rfl
  -- a new name in the first h places
  let M : Finset (Fin L) := ((J.erase j).biUnion fun k => seen h S k) \ A
  have hMc : (M.card:ℝ) ≤ N := by
    have h1 : M.card ≤ ∑ k ∈ J.erase j, (seen h S k).card := (card_le_card sdiff_subset).trans
      card_biUnion_le
    have h2 : ∑ k ∈ J.erase j, (seen h S k).card ≤ ∑ k ∈ J.erase j, (S k).card :=
      sum_le_sum fun k _ => card_image_le.trans (card_filter_le _ _)
    have h3 : ∑ k ∈ J.erase j, (S k).card ≤ spent J S :=
      sum_le_sum_of_subset (erase_subset _ _)
    exact_mod_cast (h1.trans h2).trans (h3.trans (by omega))
  let vf : ℝ := if f then 0 else level True m (r-1) e₁ (N*e₂)
  let vm : ℝ := if m then 0 else level f True (r-1) e₁ (N*e₂)
  have hr0 : 0 ≤ r-1 := by linarith
  have hvf : 0 ≤ vf := by unfold vf; split; exacts [le_rfl,level_nonneg _ _ hr0 he1 hNe]
  have hvm : 0 ≤ vm := by unfold vm; split; exacts [le_rfl,level_nonneg _ _ hr0 he1 hNe]
  have hl0 := level_nonneg f m hr0 he1 hNe
  have hbound (c : Fin L) : level (Found J a h (grow S j i c)) (Matched J A h (grow S j i c))
      ((N:ℝ)-spent J (grow S j i c)) e₁ (N*e₂) ≤
      level f m (r-1) e₁ (N*e₂) + (if c = a then vf else 0) + if c ∈ M then vm else 0 := by
    rw [hsp]
    have hs (k) : seen h (grow S j i c) k = if k = j then insert c (seen h S k) else seen h S k := by
      rw [seen_grow]; simp [hih]
    have hf' : Found J a h (grow S j i c) ↔ f ∨ c = a := by
      unfold f Found
      constructor
      · rintro ⟨k,hk,hka⟩
        rw [hs] at hka
        split at hka
        · rcases mem_insert.mp hka with e | e
          · exact .inr e.symm
          · exact .inl ⟨k,hk,e⟩
        · exact .inl ⟨k,hk,hka⟩
      · rintro (⟨k,hk,hka⟩ | e)
        · refine ⟨k,hk,?_⟩
          rw [hs]; split
          · exact mem_insert_of_mem hka
          · exact hka
        · refine ⟨j,hj,?_⟩
          rw [hs,if_pos rfl,e]; exact mem_insert_self _ _
    have hm' : Matched J A h (grow S j i c) → m ∨ c ∈ M := by
      rintro ⟨k,hk,l,hl,hkl,d,hdA,hdk,hdl⟩
      rw [hs] at hdk hdl
      by_cases h1 : k = j
      · subst h1
        rw [if_pos rfl] at hdk
        rw [if_neg hkl.symm] at hdl
        rcases mem_insert.mp hdk with e | e
        · right
          rw [← e]
          exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨l,mem_erase.mpr ⟨hkl.symm,hl⟩,hdl⟩,hdA⟩
        · exact .inl ⟨k,hk,l,hl,hkl,d,hdA,e,hdl⟩
      · rw [if_neg h1] at hdk
        by_cases h2 : l = j
        · subst h2
          rw [if_pos rfl] at hdl
          rcases mem_insert.mp hdl with e | e
          · right
            rw [← e]
            exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨hkl,hk⟩,hdk⟩,hdA⟩
          · exact .inl ⟨k,hk,l,hl,hkl,d,hdA,hdk,e⟩
        · rw [if_neg h2] at hdl
          exact .inl ⟨k,hk,l,hl,hkl,d,hdA,hdk,hdl⟩
    have hmm : m → Matched J A h (grow S j i c) := by
      rintro ⟨k,hk,l,hl,hkl,d,hdA,hdk,hdl⟩
      have up (k) (hd : d ∈ seen h S k) : d ∈ seen h (grow S j i c) k := by
        rw [hs]; split
        · exact mem_insert_of_mem hd
        · exact hd
      exact ⟨k,hk,l,hl,hkl,d,hdA,up k hdk,up l hdl⟩
    by_cases hca : c = a
    · have hcM : c ∉ M := fun e => (mem_sdiff.mp e).2 (hca ▸ ha)
      have h1 : Found J a h (grow S j i c) = True := propext ⟨fun _ => trivial,fun _ =>
        hf'.mpr (.inr hca)⟩
      have h2 : Matched J A h (grow S j i c) = m := propext ⟨fun e => (hm' e).resolve_right hcM,hmm⟩
      rw [h1,h2,if_pos hca,if_neg hcM,add_zero]
      by_cases hf : f
      · have : f = True := propext ⟨fun _ => trivial,fun _ => hf⟩
        rw [← this]; linarith
      · have : vf = level True m (r-1) e₁ (N*e₂) := if_neg hf
        rw [this]; linarith
    · have h1 : Found J a h (grow S j i c) = f := propext ⟨fun e => (hf'.mp e).resolve_right hca,
        fun e => hf'.mpr (.inl e)⟩
      rw [h1,if_neg hca,add_zero]
      by_cases hcM : c ∈ M
      · rw [if_pos hcM]
        by_cases hm : m
        · have h2 : Matched J A h (grow S j i c) = m := propext ⟨fun _ => hm,hmm⟩
          rw [h2]; linarith
        · by_cases hm2 : Matched J A h (grow S j i c)
          · have h2 : Matched J A h (grow S j i c) = True := propext ⟨fun _ => trivial,fun _ => hm2⟩
            have : vm = level f True (r-1) e₁ (N*e₂) := if_neg hm
            rw [h2,this]; linarith
          · have h2 : Matched J A h (grow S j i c) = m := propext ⟨fun e => absurd e hm2,hmm⟩
            rw [h2]; linarith
      · have h2 : Matched J A h (grow S j i c) = m :=
          propext ⟨fun e => (hm' e).resolve_right hcM,hmm⟩
        rw [h2,if_neg hcM]; linarith
  have hchE : 0 ≤ chance (ρ j) (S j) := hch _ _
  have hA1 : chance (ρ j) (insert (i,a) (S j)) ≤ e₁ * chance (ρ j) (S j) :=
    hfind j hj _ (hEc j hj) i hih hip
  have hA2 : ∑ c ∈ M, chance (ρ j) (insert (i,c) (S j)) ≤ N*e₂ * chance (ρ j) (S j) := by
    calc _ ≤ ∑ _c ∈ M, e₂ * chance (ρ j) (S j) := by
          refine sum_le_sum fun c hcM => ?_
          by_cases hcn : c ∈ names (S j)
          · rw [chance_inconsistent _ fun hcon => (insert_consistent hcon (hiS c)).2 hcn]
            exact mul_nonneg he2 hchE
          · exact hmatch j hj _ (hEc j hj) i hih c (mem_sdiff.mp hcM).2 hcn
      _ = M.card * (e₂ * chance (ρ j) (S j)) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ N * (e₂ * chance (ρ j) (S j)) := mul_le_mul_of_nonneg_right hMc (mul_nonneg he2 hchE)
      _ = _ := by ring
  have hstep := level_step f m hr he1 hNe
  have e1 : (if f then 0 else e₁*level True m (r-1) e₁ (N*e₂)) = e₁*vf := by
    unfold vf; split <;> simp
  have e2 : (if m then 0 else N*e₂*level f True (r-1) e₁ (N*e₂)) = N*e₂*vm := by
    unfold vm; split <;> simp
  rw [e1,e2] at hstep
  calc _ ≤ ∑ c, chance (ρ j) (insert (i,c) (S j)) * rest *
        (level f m (r-1) e₁ (N*e₂) + (if c = a then vf else 0) + if c ∈ M then vm else 0) :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hbound c) (mul_nonneg (hch _ _) hrest)
    _ = chance (ρ j) (S j) * rest * level f m (r-1) e₁ (N*e₂) +
        chance (ρ j) (insert (i,a) (S j)) * rest * vf +
        (∑ c ∈ M, chance (ρ j) (insert (i,c) (S j))) * rest * vm := by
        simp only [mul_add,sum_add_distrib,mul_ite,mul_zero]
        rw [← sum_mul,← sum_mul,chance_split,sum_ite_mem,univ_inter,← sum_mul,← sum_mul]
        simp
    _ ≤ chance (ρ j) (S j) * rest * level f m (r-1) e₁ (N*e₂) +
        e₁ * chance (ρ j) (S j) * rest * vf + N*e₂ * chance (ρ j) (S j) * rest * vm := by gcongr
    _ = chance (ρ j) (S j) * rest * (level f m (r-1) e₁ (N*e₂) + e₁*vf + N*e₂*vm) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hstep (mul_nonneg hchE hrest)

open Classical in
/-- Chance that a reading procedure finds both the distinguished name and a
repeated companion on the rows in J. -/
theorem pattern_bound (hL : 0 < L) {hh : h ≤ L} (ha : a ∈ A) {ρ : Fin T → Perm (Fin L) → ℝ}
    (h0 : ∀ j G, 0 ≤ ρ j G) {N : ℕ} {e₁ e₂ : ℝ} (he1 : 0 ≤ e₁) (he2 : 0 ≤ e₂)
    (hfind : ∀ j ∈ J, ∀ E : Entries (Fin L), E.card ≤ N → ∀ i : Fin L, i.val < h → i ∉ places E →
      chance (ρ j) (insert (i,a) E) ≤ e₁ * chance (ρ j) E)
    (hmatch : ∀ j ∈ J, ∀ E : Entries (Fin L), E.card ≤ N → ∀ i : Fin L, i.val < h →
      ∀ c, c ∉ A → c ∉ names E → chance (ρ j) (insert (i,c) E) ≤ e₂ * chance (ρ j) E)
    {limit : Asked T (L+o) → Prop} (hc : Closed limit)
    (hN : ∀ R, limit R → ∑ j ∈ J, (R j).card ≤ N)
    (t : Tree T (L+o)) (ht : t.legal limit fun _ => ∅) :
    fold hh (fun S _ => (∏ k, chance (ρ k) (S k)) *
        if Found J a h S ∧ Matched J A h S then 1 else 0) t (fun _ => ∅) ≤
      (∏ k, ∑ G, ρ k G) * ((N:ℝ)^2*(e₁*(N*e₂))) := by
  have hch (k E) : 0 ≤ chance (ρ k) E := chance_nonneg (h0 k) E
  have hNe : 0 ≤ (N:ℝ)*e₂ := by positivity
  have hsp (R : Asked T (L+o)) (S : History T L) (hS : Within hh S R) (hR : limit R)
      (hcon : ∀ k, Consistent (S k)) : spent J S ≤ N :=
    (sum_le_sum fun j _ => within_card hS j (hcon j)).trans (hN R hR)
  refine (fold_super (limit:=limit) hL hc (U:=fun S => (∏ k, chance (ρ k) (S k)) *
    level (Found J a h S) (Matched J A h S) ((N:ℝ)-spent J S) e₁ (N*e₂)) ?_ ?_ t _ _ ht
    (within_empty _)).trans (le_of_eq ?_)
  · intro R S q hS hR _
    by_cases hcon : ∀ k, Consistent (S k)
    · refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun k _ => hch k _)
      have hr : (0:ℝ) ≤ (N:ℝ)-spent J S := by
        have : (spent J S:ℝ) ≤ N := by exact_mod_cast hsp R S hS hR hcon
        linarith
      split
      · rename_i hfm
        unfold level
        rw [if_pos hfm.1,if_pos hfm.2]
      · exact level_nonneg _ _ hr he1 hNe
    · push Not at hcon
      obtain ⟨k,hk⟩ := hcon
      rw [prod_eq_zero (mem_univ k) (chance_inconsistent _ hk),zero_mul,zero_mul]
  · intro R S j i hS hR
    refine pattern_step ha h0 he1 he2 hfind hmatch S j i fun hj hcon hip => ?_
    have h1 : ∑ k ∈ J, (S k).card + 1 ≤
        ∑ k ∈ J, (Function.update R j (insert (spots hh (.inl i)) (R j)) k).card := by
      rw [← add_sum_erase _ _ hj,← add_sum_erase J (fun k =>
        (Function.update R j (insert (spots hh (.inl i)) (R j)) k).card) hj]
      have h2 : (S j).card + 1 ≤
          (Function.update R j (insert (spots hh (.inl i)) (R j)) j).card := by
        rw [Function.update_self]
        have h3 : ((S j).image fun e => spots (o:=o) hh (.inl e.1)).card = (S j).card := by
          refine card_image_of_injOn fun e he f hf hef => ?_
          exact (hcon j).1 he hf (Sum.inl_injective ((spots hh).injective hef))
        have h4 : spots (o:=o) hh (.inl i) ∉ (S j).image fun e => spots (o:=o) hh (.inl e.1) := by
          intro hm
          obtain ⟨e,he,hei⟩ := mem_image.mp hm
          have : e.1 = i := Sum.inl_injective ((spots hh).injective hei)
          exact hip (mem_image.mpr ⟨e,he,this⟩)
        rw [← h3,← card_insert_of_notMem h4]
        refine card_le_card (insert_subset_insert _ fun x hx => ?_)
        obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        exact hS j e he
      have h5 : ∑ k ∈ J.erase j, (S k).card ≤ ∑ k ∈ J.erase j,
          (Function.update R j (insert (spots hh (.inl i)) (R j)) k).card := by
        refine sum_le_sum fun k hk => ?_
        rw [Function.update_of_ne (mem_erase.mp hk).1]
        exact within_card hS k (hcon k)
      omega
    exact h1.trans (hN _ hR)
  · have hf : ¬ Found J a h (fun _ => ∅ : History T L) := by
      rintro ⟨j,_,hj⟩
      simp [seen,cut,names] at hj
    have hm : ¬ Matched J A h (fun _ => ∅ : History T L) := by
      rintro ⟨j,_,k,_,_,c,_,hj,_⟩
      simp [seen,cut,names] at hj
    have hs : spent J (fun _ => ∅ : History T L) = 0 := by simp [spent]
    rw [hs]
    unfold level
    rw [if_neg hf,if_neg hm,Nat.cast_zero,sub_zero]
    congr 1
    refine prod_congr rfl fun k _ => ?_
    unfold chance
    refine sum_congr rfl fun G _ => ?_
    have : matches_ ∅ G := fun e he => absurd he (notMem_empty e)
    rw [if_pos this,mul_one]

#print axioms JointRanks.Rare.pattern_bound
end JointRanks.Rare
