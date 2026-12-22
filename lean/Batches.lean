import CodeSharp
import Labels

/-! The electorates for the threshold. The names of a group form batches with one label each
per code letter. A code word is used with every batch in turn, and a few extra voters go
through all names of every group. Every name then has about the same frequency. -/
noncomputable section
namespace JointRanks.Predict
open Finset Equiv JointRanks.Reading JointRanks.Rare
variable {k m n d L p : ℕ} {A S : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]
  [AddCommGroup S]

/-- Residues are used equally often, up to one. -/
theorem residue_count (L : ℕ) {g : ℕ} (_hg : 0 < g) (c : ℕ) :
    ((univ.filter fun l : Fin L => l.val % g = c).card:ℝ) ≤ L/g+1 := by
  have h1 : (univ.filter fun l : Fin L => l.val % g = c).card ≤ (range (L/g+1)).card := by
    refine card_le_card_of_injOn (fun l => l.val/g) (fun l _ => ?_) fun l hl l' hl' h => ?_
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right l.isLt.le))
    · have h2 := (mem_filter.mp hl).2
      have h3 := (mem_filter.mp hl').2
      refine Fin.ext ?_
      rw [← Nat.div_add_mod l.val g,← Nat.div_add_mod l'.val g,h2,h3]
      dsimp only at h
      rw [h]
  rw [card_range] at h1
  refine (Nat.cast_le.mpr h1).trans ?_
  push_cast
  have := Nat.cast_div_le (α:=ℝ) (m:=L) (n:=g)
  linarith

/-- Code words use the letters at a fixed place equally often. -/
theorem letter_count (φ : (Fin k → A) →+ S) [Fintype φ.ker]
    (hφ : ∀ I : Finset (Fin k), I.card ≤ d → ∀ δ : S, ∃ e : Fin k → A, (∀ i ∈ I, e i = 0) ∧ φ e = δ)
    (hd : 1 ≤ d) (i : Fin k) (y : A) :
    (univ.filter fun c : φ.ker => c.1 i = y).card*Fintype.card A = Fintype.card φ.ker := by
  have h1 (y : A) : (univ.filter fun c : φ.ker => c.1 i = y).card =
      (univ.filter fun c : φ.ker => c.1 i = 0).card := by
    obtain ⟨e,he,h2⟩ := hφ {i} (by simpa using hd) (φ fun _ => y)
    have h3 : (fun _ => y)-e ∈ φ.ker := by rw [AddMonoidHom.mem_ker,map_sub,h2,sub_self]
    have h4 : e i = 0 := he i (mem_singleton_self i)
    refine card_bij' (fun c _ => c-⟨_,h3⟩) (fun c _ => c+⟨_,h3⟩) (fun c hc => ?_) (fun c hc => ?_)
      (fun c _ => by simp) fun c _ => by simp
    · have := (mem_filter.mp hc).2
      simp [h4,this]
    · have := (mem_filter.mp hc).2
      simp [h4,this]
  have h2 : ∑ y : A, (univ.filter fun c : φ.ker => c.1 i = y).card = Fintype.card φ.ker := by
    rw [← card_univ]
    exact (card_eq_sum_card_fiberwise (f:=fun c : φ.ker => c.1 i) (s:=univ) (t:=univ) (by simp)).symm
  simp only [h1] at h2
  rw [sum_const,card_univ,smul_eq_mul] at h2
  rw [h1,mul_comm,h2]

/-- The voters: a round and a code word, or an extra voter. -/
abbrev Crowd (L p : ℕ) (φ : (Fin k → A) →+ S) := (Fin L × φ.ker) ⊕ Fin p

variable {g : Fin k → ℕ} [∀ i, NeZero (g i)]

/-- The names of group i. -/
abbrev Batch (A : Type) (g : Fin k → ℕ) (i : Fin k) := A × ZMod (g i)

omit [AddCommGroup A] [DecidableEq A] in
theorem batch_card (i : Fin k) : Fintype.card (Batch A g i) = Fintype.card A*g i := by
  rw [Fintype.card_prod,ZMod.card]

/-- The labels of a voter, for the code words shifted by r. -/
def lab (φ : (Fin k → A) →+ S) (r : Fin k → A) : Crowd L p φ → ∀ i, Batch A g i
  | .inl (l,c) => fun i => (c.1 i+r i,(l.val:ZMod (g i)))
  | .inr e => fun i => (Fintype.equivFin (Batch A g i)).symm
      ⟨e.val % Fintype.card (Batch A g i),Nat.mod_lt _ Fintype.card_pos⟩

/-- No name is used much more often than the average one of its group. -/
theorem lab_count (φ : (Fin k → A) →+ S) [Fintype φ.ker]
    (hφ : ∀ I : Finset (Fin k), I.card ≤ d → ∀ δ : S, ∃ e : Fin k → A, (∀ i ∈ I, e i = 0) ∧ φ e = δ)
    (hd : 1 ≤ d) (r : Fin k → A) (hn : L*Fintype.card φ.ker+p = n) (i : Fin k) (b : Batch A g i) :
    ((univ.filter fun j : Crowd L p φ => lab φ r j i = b).card:ℝ) ≤
      n/(Fintype.card (Batch A g i):ℝ)+((Fintype.card φ.ker:ℝ)/Fintype.card A+1) := by
  have hg : 0 < g i := NeZero.pos _
  have hA : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have hg' : (0:ℝ) < g i := Nat.cast_pos.mpr hg
  have h1 : (univ.filter fun j : Crowd L p φ => lab φ r j i = b).card =
      (univ.filter fun l : Fin L => l.val % g i = b.2.val).card*
        (univ.filter fun c : φ.ker => c.1 i = b.1-r i).card+
          (univ.filter fun e : Fin p => e.val % Fintype.card (Batch A g i) =
            (Fintype.equivFin (Batch A g i) b).val).card := by
    rw [← card_product,← card_map (Function.Embedding.inl : _ ↪ Crowd L p φ),
      ← card_map (Function.Embedding.inr : _ ↪ Crowd L p φ),← card_union_of_disjoint]
    · congr 1
      ext j
      rw [mem_filter,mem_union]
      rcases j with ⟨l,c⟩ | e
      · constructor
        · rintro ⟨-,h⟩
          have h1 : c.1 i+r i = b.1 := congrArg Prod.fst h
          have h2 : (l.val:ZMod (g i)) = b.2 := congrArg Prod.snd h
          refine .inl (Finset.mem_map.mpr ⟨(l,c),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
            mem_filter.mpr ⟨mem_univ _,eq_sub_of_add_eq h1⟩⟩,rfl⟩)
          rw [← h2,ZMod.val_natCast]
        · rintro (h | h)
          · obtain ⟨⟨l',c'⟩,h1,h2⟩ := Finset.mem_map.mp h
            cases Sum.inl.inj h2
            obtain ⟨h3,h4⟩ := mem_product.mp h1
            refine ⟨mem_univ _,Prod.ext (add_eq_of_eq_sub (mem_filter.mp h4).2) ?_⟩
            change (l.val:ZMod (g i)) = b.2
            rw [← ZMod.natCast_zmod_val b.2,← (mem_filter.mp h3).2,ZMod.natCast_mod]
          · obtain ⟨_,_,h2⟩ := Finset.mem_map.mp h
            exact absurd h2 (by simp)
      · constructor
        · rintro ⟨-,h⟩
          have h1 := (Equiv.symm_apply_eq _).mp h
          exact .inr (Finset.mem_map.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,congrArg Fin.val h1⟩,rfl⟩)
        · rintro (h | h)
          · obtain ⟨_,_,h2⟩ := Finset.mem_map.mp h
            exact absurd h2 (by simp)
          · obtain ⟨e',h1,h2⟩ := Finset.mem_map.mp h
            obtain rfl := Sum.inr.inj h2
            exact ⟨mem_univ _,(Equiv.symm_apply_eq _).mpr (Fin.ext (mem_filter.mp h1).2)⟩
    · rw [disjoint_left]
      intro j hj hj'
      obtain ⟨_,_,rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨_,_,h⟩ := Finset.mem_map.mp hj'
      simp at h
  have h2 := residue_count L hg b.2.val
  have h3 := residue_count p (g:=Fintype.card (Batch A g i)) Fintype.card_pos
    (Fintype.equivFin (Batch A g i) b).val
  have h4 := letter_count φ hφ hd i (b.1-r i)
  have h5 : ((univ.filter fun c : φ.ker => c.1 i = b.1-r i).card:ℝ) =
      (Fintype.card φ.ker:ℝ)/Fintype.card A := by
    rw [eq_div_iff hA.ne']; exact_mod_cast h4
  rw [h1,Nat.cast_add,Nat.cast_mul,h5]
  have h6 := mul_le_mul_of_nonneg_right h2
    (show 0 ≤ (Fintype.card φ.ker:ℝ)/Fintype.card A by positivity)
  refine (add_le_add h6 h3).trans (le_of_eq ?_)
  rw [batch_card,← hn]
  push_cast
  field_simp
  ring

omit [DecidableEq A] in
/-- Different cosets give the same tables. -/
theorem lab_match (φ : (Fin k → A) →+ S)
    (hφ : ∀ I : Finset (Fin k), I.card ≤ d → ∀ δ : S, ∃ e : Fin k → A, (∀ i ∈ I, e i = 0) ∧ φ e = δ)
    (r r' : Fin k → A) (I : Finset (Fin k)) (hI : I.card ≤ d) :
    ∃ σ : Perm (Crowd L p φ), ∀ j, ∀ i ∈ I, (lab φ r' (σ j) i : Batch A g i) = lab φ r j i := by
  obtain ⟨e,he,hδ⟩ := hφ I hI (φ r'-φ r)
  have hker : r+e-r' ∈ φ.ker := by
    rw [AddMonoidHom.mem_ker,map_sub,map_add,hδ]; abel
  refine ⟨Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight ⟨_,hker⟩)) (Equiv.refl _),
    fun j i hi => ?_⟩
  rcases j with ⟨l,c⟩ | j
  · simp only [Equiv.sumCongr_apply,Sum.map_inl,Equiv.prodCongr_apply,Prod.map_apply,
      Equiv.refl_apply,Equiv.coe_addRight,lab,AddSubgroup.coe_add,Pi.add_apply,Pi.sub_apply,he i hi]
    refine Prod.ext ?_ rfl
    simp only
    abel
  · rfl

variable {f : ℕ} [Fintype S]

/-- No prediction from the tables beats 1/|S| by more than the share of the extra voters. -/
theorem lab_hidden {pos : Names (Batch A g) f ≃ Fin m} (hpos : ∀ i, (pos (.inl ⟨i,0⟩)).val = i.val)
    (hk : k ≤ m) (φ : (Fin k → A) →+ S) (hn : 0 < n) (E : Fin n ≃ Crowd L p φ) (r : S → Fin k → A)
    (hr : ∀ s, φ (r s) = s) (q : Finset (Fin m) → ℝ) (hq : Law q) :
    ∃ s, overlap q (sets hk fun v => shifted pos (lab φ (r s) (E v))) ≤
      1/(Fintype.card S:ℝ)+p/n := by
  classical
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let P (s : S) (v : Fin n) : Ballot m := shifted pos (lab φ (r s) (E v))
  let F (s : S) : Finset (Finset (Fin m)) :=
    (univ.filter fun v => ∃ c, E v = .inl c).image fun v => heads hk (P s v)
  have hdis : ((univ : Finset S) : Set S).PairwiseDisjoint F := by
    intro s _ s' _ hne
    rw [Function.onFun,disjoint_left]
    intro T h1 h2
    obtain ⟨v,hv0,hv⟩ := mem_image.mp h1
    obtain ⟨v',hv0',hv'⟩ := mem_image.mp h2
    obtain ⟨⟨l,c⟩,hc⟩ := (mem_filter.mp hv0).2
    obtain ⟨⟨l',c'⟩,hc'⟩ := (mem_filter.mp hv0').2
    have h3 := heads_injective hpos hk (hv.trans hv'.symm)
    rw [hc,hc'] at h3
    have h4 : c.1+r s = c'.1+r s' := funext fun i => congrArg Prod.fst (congrFun h3 i)
    have h5 := congrArg φ h4
    rw [map_add,map_add,(AddMonoidHom.mem_ker).mp c.2,(AddMonoidHom.mem_ker).mp c'.2,zero_add,
      zero_add,hr,hr] at h5
    exact hne h5
  have hextra : (univ.filter fun v => ¬∃ c, E v = .inl c).card ≤ p := by
    have h1 : (univ.filter fun v => ¬∃ c, E v = .inl c) ⊆
        (univ : Finset (Fin p)).image fun e => E.symm (.inr e) := by
      intro v hv
      have h2 := (mem_filter.mp hv).2
      rcases h3 : E v with c | e
      · exact absurd ⟨c,h3⟩ h2
      · exact mem_image.mpr ⟨e,mem_univ e,by rw [← h3,Equiv.symm_apply_apply]⟩
    exact (card_le_card h1).trans (card_image_le.trans (by simp))
  have hover (s) : overlap q (sets hk (P s)) ≤ ∑ T ∈ F s, q T+p/n := by
    unfold overlap
    rw [← sum_add_sum_compl (F s)]
    refine add_le_add (sum_le_sum fun T _ => min_le_left _ _)
      ((sum_le_sum fun T _ => min_le_right _ _).trans ?_)
    unfold sets
    rw [← sum_div,← Nat.cast_sum]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) hn'.le
    rw [← card_biUnion]
    · refine (card_le_card fun v hv => ?_).trans hextra
      obtain ⟨T,hT,h1⟩ := mem_biUnion.mp hv
      refine mem_filter.mpr ⟨mem_univ v,fun h2 => mem_compl.mp hT ?_⟩
      exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ v,h2⟩,(mem_filter.mp h1).2⟩
    · intro T _ T' _ hne
      rw [Function.onFun,disjoint_left]
      intro v h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have htotal : ∑ s, ∑ T ∈ F s, q T ≤ 1 := by
    rw [← sum_biUnion hdis,← hq.2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun T _ _ => hq.1 T
  have hS : (0:ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le (s:=(univ : Finset S)) (f:=fun s => ∑ T ∈ F s, q T)
    (g:=fun _ => 1/(Fintype.card S:ℝ)) ⟨0,mem_univ _⟩ (by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div_cancel hS.ne']; exact htotal)
  exact ⟨s,(hover s).trans (add_le_add_left hs _)⟩

#print axioms JointRanks.Predict.lab_count
#print axioms JointRanks.Predict.lab_match
#print axioms JointRanks.Predict.lab_hidden
end JointRanks.Predict
