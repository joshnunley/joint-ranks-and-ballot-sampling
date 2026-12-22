import Plateau

/-! The end of the plateau in terms of lists that start at rank two: μ_* = 1-P. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real JointRanks.Reading JointRanks.Rankings
variable {k N : ℕ} {P : Fin N → Ballot k} {z : Fin k → ℝ} {s : Fin N → Fin k → ℝ}

/-- Lists that start at rank two. The name at rank one of the ballot does not take part, so
it has no amount and no load there. There is no budget. -/
structure Late (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ) : Prop where
  low : ∀ v i, 0 ≤ s v i
  high : ∀ v i, s v i ≤ z (P v i)
  cost : ∀ a, 0 ≤ z a
  first : ∀ v i, i.val = 0 → s v i = 0
  load : ∀ a, ∑ v, (if ((P v).symm a).val = 0 then 0 else later (s v) ((P v).symm a)) ≤ 1

/-- The mean returns minus the mean costs of such lists. -/
def profits : Set ℝ := {p | ∃ (k N : ℕ) (P : Fin N → Ballot k) (z : Fin k → ℝ)
  (s : Fin N → Fin k → ℝ), 0 < N ∧ Late P z s ∧ p = (∑ v, gain (s v)-∑ a, z a)/N}

/-- The number written P in the paper. -/
def profit : ℝ := sSup profits

/-- The return is the load of the second name. -/
theorem Late.gain_one (h : Late P z s) (v : Fin N) : gain (s v) ≤ 1 := by
  by_cases hk : 1 < k
  · have e1 : gain (s v) = later (s v) ⟨1,hk⟩ := by
      unfold gain later
      refine sum_congr rfl fun j _ => ?_
      split
      · rfl
      · rename_i hj
        rw [h.first v j (by rw [Fin.le_def] at hj; simp only at hj; omega),zero_div]
    rw [e1]
    refine le_trans ?_ (h.load (P v ⟨1,hk⟩))
    refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun w => if ((P w).symm (P v ⟨1,hk⟩)).val = 0
      then 0 else later (s w) ((P w).symm (P v ⟨1,hk⟩))) (fun w _ => ?_) (mem_univ v))
    · simp
    · split
      exacts [le_rfl,later_nonneg (h.low w) _]
  · have : gain (s v) = 0 := sum_eq_zero fun i _ => by
      rw [h.first v i (by have := i.isLt; omega),zero_div]
    rw [this]; exact zero_le_one

/-- A private first name brings every list to return one. -/
theorem Late.complete (h : Late P z s) (hN : 0 < N) :
    share (1-(∑ v, gain (s v)-∑ a, z a)/N) = 1 ∧ 0 < 1-(∑ v, gain (s v)-∑ a, z a)/N := by
  classical
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  set μ := 1-(∑ v, gain (s v)-∑ a, z a)/N with hμ
  have hμN : μ*N = ∑ a, z a+∑ v, (1-gain (s v)) := by
    rw [hμ,sum_sub_distrib]; simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp; ring
  have hz : 0 ≤ ∑ a, z a := sum_nonneg fun a _ => h.cost a
  have hg : 0 ≤ ∑ v, (1-gain (s v)) := sum_nonneg fun v _ => sub_nonneg.mpr (h.gain_one v)
  have hμ0 : 0 < μ := by
    by_contra hn
    have h1 : μ*N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hN'.le
    have h2 (v) : gain (s v) ≤ ∑ a, z a := by
      rw [← Equiv.sum_comp (P v)]
      refine sum_le_sum fun i _ => ?_
      exact (div_le_self (h.low v i) (by have := Nat.cast_nonneg (α:=ℝ) i.val; linarith)).trans
        (h.high v i)
    have h3 : (N:ℝ) = ∑ v, (1-gain (s v))+∑ v, gain (s v) := by
      rw [← sum_add_distrib]; simp
    have h4 : ∑ v, gain (s v) ≤ ∑ _v : Fin N, ∑ a, z a := sum_le_sum fun v _ => h2 v
    have h5 : ∑ a, z a = 0 := by linarith
    rw [h5,sum_const_zero] at h4
    linarith
  refine ⟨le_antisymm (share_one hμ0.le) ?_,hμ0⟩
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have h1 : μ = 1 := by rw [hμ]; simp [gain]
    rw [h1]
    exact ((share_eq_one one_pos).mpr (by linarith [edge_bounds.2])).ge
  let a (v : Fin N) : Fin k ↪ Fin k ⊕ Fin N :=
    ⟨fun i => if i.val = 0 then .inr v else .inl (P v i),fun i j hij => by
      dsimp only at hij
      split at hij <;> split at hij
      · exact Fin.ext (by omega)
      · cases hij
      · cases hij
      · exact (P v).injective (Sum.inl.inj hij)⟩
  let c : Fin k ⊕ Fin N → ℝ := Sum.elim z fun v => 1-gain (s v)
  let x (v : Fin N) (i : Fin k) : ℝ := if i.val = 0 then 1-gain (s v) else s v i
  have hx0 (v i) : 0 ≤ x v i := by
    simp only [x]; split
    exacts [sub_nonneg.mpr (h.gain_one v),h.low v i]
  have hgain (v) : gain (x v) = 1 := by
    have h1 : gain (x v) = ∑ i : Fin k, (if i = ⟨0,hk⟩ then 1-gain (s v) else 0)+gain (s v) := by
      unfold gain
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [x]
      by_cases hi : i.val = 0
      · rw [if_pos hi,if_pos (Fin.ext hi),h.first v i hi,hi]; simp; rfl
      · rw [if_neg hi,if_neg (fun h' => hi (by rw [h'])),zero_add]
    rw [h1,sum_ite_eq',if_pos (mem_univ _),sub_add_cancel]
  have hlater (v) (i : Fin k) (hi : i.val ≠ 0) : later (x v) i = later (s v) i := by
    unfold later
    refine sum_congr rfl fun j _ => ?_
    split
    · rename_i hij
      simp only [x]
      rw [if_neg (by rw [Fin.le_def] at hij; omega)]
    · rfl
  have h1 := lists_share (μ:=μ) hN a c x hx0 (fun v i => ?_) (fun b => ?_) (fun b => ?_) ?_
  · refine le_trans (le_of_eq ?_) h1
    simp only [hgain]
    simp [hN'.ne']
  · change (if i.val = 0 then 1-gain (s v) else s v i) ≤
      Sum.elim z (fun v => 1-gain (s v)) (if i.val = 0 then .inr v else .inl (P v i))
    split
    exacts [le_rfl,h.high v i]
  · rcases b with b | v
    exacts [h.cost b,sub_nonneg.mpr (h.gain_one v)]
  · rcases b with b | w
    · refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (h.load b)
      rw [sum_eq_single ((P v).symm b)]
      · change (if (if ((P v).symm b).val = 0 then (.inr v : Fin k ⊕ Fin N) else
          .inl (P v ((P v).symm b))) = .inl b then later (x v) ((P v).symm b) else 0) = _
        by_cases hi : ((P v).symm b).val = 0
        · rw [if_pos hi,if_pos hi,if_neg (by simp)]
        · rw [if_neg hi,if_neg hi,if_pos (by simp),hlater v _ hi]
      · intro i _ hi
        refine if_neg fun h' => ?_
        change (if i.val = 0 then (.inr v : Fin k ⊕ Fin N) else .inl (P v i)) = .inl b at h'
        split at h'
        · cases h'
        · exact hi (by rw [← Sum.inl.inj h',Equiv.symm_apply_apply])
      · simp
    · rw [sum_eq_single w]
      · rw [sum_eq_single ⟨0,hk⟩]
        · rw [← gain_first _ hk,hgain]; split
          exacts [le_rfl,zero_le_one]
        · intro i _ hi
          refine if_neg fun h' => ?_
          change (if i.val = 0 then (.inr w : Fin k ⊕ Fin N) else .inl (P w i)) = .inr w at h'
          split at h'
          · exact hi (Fin.ext (by assumption))
          · cases h'
        · simp
      · intro v _ hv
        refine sum_eq_zero fun i _ => if_neg fun h' => ?_
        change (if i.val = 0 then (.inr v : Fin k ⊕ Fin N) else .inl (P v i)) = .inr w at h'
        split at h'
        · exact hv (Sum.inr.inj h')
        · cases h'
      · simp
  · rw [Fintype.sum_sum_type,hμN]
    exact le_rfl

theorem profits_bounded : BddAbove profits := by
  refine ⟨1,?_⟩
  rintro _ ⟨k,N,P,z,s,hN,h,rfl⟩
  linarith [(h.complete hN).2]

theorem profits_zero : 0 ∈ profits := by
  refine ⟨0,1,fun _ => Equiv.refl _,fun _ => 0,fun _ _ => 0,one_pos,
    ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ => le_rfl,fun _ _ _ => rfl,fun a => a.elim0⟩,?_⟩
  simp [gain]

theorem profit_le : profit ≤ 1-edge := by
  refine csSup_le ⟨_,profits_zero⟩ ?_
  rintro _ ⟨k,N,P,z,s,hN,h,rfl⟩
  obtain ⟨h1,h2⟩ := h.complete hN
  linarith [(share_eq_one h2).mp h1]

/-- One choice of lists with return above 1-ε² at the edge. -/
theorem Fits.late (h : Fits edge P z s) (hN : 0 < N) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1/2)
    (hr : (1-ε^2)*N ≤ ∑ v, gain (s v)) : 1-edge-3*ε ≤ profit := by
  classical
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have : ∑ v, gain (s v) = 0 := by simp [gain]
      rw [this] at hr
      have : 0 < (1-ε^2)*N := by apply mul_pos _ hN'; nlinarith
      linarith
    · exact hk
  set o : Fin k := ⟨0,hk⟩ with ho
  have hlo (v) : later (s v) ((P v).symm (P v o)) = gain (s v) := by
    rw [Equiv.symm_apply_apply,gain_first _ hk]
  set A : Finset (Fin N) := univ.filter fun v => 1-ε < gain (s v) with hA
  set G : Finset (Fin k) := A.image fun v => P v o with hG
  have hinj : Set.InjOn (fun v => P v o) (A : Set (Fin N)) := by
    intro v hv w hw hvw
    by_contra hne
    have h1 := h.load (P v o)
    have h2 : ∑ u ∈ ({v,w} : Finset (Fin N)), later (s u) ((P u).symm (P v o)) ≤
        ∑ u, later (s u) ((P u).symm (P v o)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ => later_nonneg (h.low u) _
    dsimp only at hvw
    rw [sum_pair hne,hlo] at h2
    rw [hvw,hlo] at h2
    have h3 := (mem_filter.mp (mem_coe.mp hv)).2
    have h4 := (mem_filter.mp (mem_coe.mp hw)).2
    rw [hvw] at h1
    linarith
  let z' (a : Fin k) : ℝ := if a ∈ G then 0 else z a
  let s' (v : Fin N) (i : Fin k) : ℝ := if i.val = 0 ∨ P v i ∈ G then 0 else s v i
  have hs' (v i) : s' v i ≤ s v i := by
    simp only [s']; split
    exacts [h.low v i,le_rfl]
  have hs0 (v i) : 0 ≤ s' v i := by
    simp only [s']; split
    exacts [le_rfl,h.low v i]
  have hlate : Late P z' s' := by
    refine ⟨hs0,fun v i => ?_,fun a => ?_,fun v i hi => ?_,fun a => ?_⟩
    · simp only [s',z']
      by_cases h1 : P v i ∈ G
      · rw [if_pos (Or.inr h1),if_pos h1]
      · rw [if_neg h1]
        split
        exacts [h.cost _,h.high v i]
    · simp only [z']; split
      exacts [le_rfl,h.cost a]
    · simp only [s']; rw [if_pos (Or.inl hi)]
    · refine le_trans (sum_le_sum fun v _ => ?_) (h.load a)
      split
      · exact later_nonneg (h.low v) _
      · exact later_mono (hs' v) _
  have hcost : ∑ a, z' a+∑ v ∈ A, s v o ≤ edge*N := by
    have h1 : ∑ a, z a = ∑ a, z' a+∑ a ∈ G, z a := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ G) z,add_comm]
      congr 1
      · rw [sum_filter]
        exact sum_congr rfl fun a _ => by simp only [z']; split <;> simp_all
      · congr 1; ext a; simp
    have h2 : ∑ v ∈ A, s v o ≤ ∑ a ∈ G, z a := by
      rw [hG,sum_image hinj]
      exact sum_le_sum fun v _ => h.high v o
    linarith [h.budget]
  have hname (a) (ha : a ∈ G) :
      ∑ v, (if ((P v).symm a).val = 0 then 0 else later (s v) ((P v).symm a)) ≤ ε := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    have h1 := h.load (P w o)
    rw [← add_sum_erase _ _ (mem_univ w),hlo] at h1
    rw [← add_sum_erase _ _ (mem_univ w),Equiv.symm_apply_apply,if_pos rfl,zero_add]
    have h2 := (mem_filter.mp hw).2
    refine le_trans (sum_le_sum (g:=fun v => later (s v) ((P v).symm (P w o))) fun v _ => ?_)
      (by linarith)
    split
    exacts [later_nonneg (h.low v) _,le_rfl]
  have hlost : ∑ v, ∑ i : Fin k, (if i.val ≠ 0 ∧ P v i ∈ G then s v i/((i.val:ℝ)+1) else 0) ≤ N*ε := by
    calc _ ≤ ∑ v, ∑ i : Fin k, (if P v i ∈ G then (if i.val = 0 then 0 else later (s v) i) else 0) := by
          refine sum_le_sum fun v _ => sum_le_sum fun i _ => ?_
          by_cases h1 : i.val = 0
          · simp [h1]
          · by_cases h2 : P v i ∈ G
            · rw [if_pos ⟨h1,h2⟩,if_pos h2,if_neg h1]
              unfold later
              refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun j : Fin k => if i ≤ j then
                s v j/((j.val:ℝ)+1) else 0) (fun j _ => ?_) (mem_univ i))
              · simp
              · split
                exacts [div_nonneg (h.low v j) (by positivity),le_rfl]
            · rw [if_neg (fun h' => h2 h'.2),if_neg h2]
      _ = ∑ v, ∑ a, (if a ∈ G then (if ((P v).symm a).val = 0 then 0 else
            later (s v) ((P v).symm a)) else 0) := by
          refine sum_congr rfl fun v _ => ?_
          rw [← Equiv.sum_comp (P v) fun a => if a ∈ G then (if ((P v).symm a).val = 0 then 0 else
            later (s v) ((P v).symm a)) else 0]
          simp only [Equiv.symm_apply_apply]
      _ = ∑ a ∈ G, ∑ v, (if ((P v).symm a).val = 0 then 0 else later (s v) ((P v).symm a)) := by
          rw [sum_comm]
          rw [← sum_subset (subset_univ G) fun a _ ha => by simp [ha]]
          exact sum_congr rfl fun a ha => sum_congr rfl fun v _ => if_pos ha
      _ ≤ ∑ _a ∈ G, ε := sum_le_sum hname
      _ = (G.card:ℝ)*ε := by rw [sum_const,nsmul_eq_mul]
      _ ≤ N*ε := by
          have : G.card ≤ N := card_image_le.trans ((card_filter_le _ _).trans (by simp))
          gcongr
  have hret : ∑ v, gain (s v) ≤ ∑ v, gain (s' v)+∑ v, s v o+N*ε := by
    refine le_trans ?_ (add_le_add le_rfl hlost)
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    have h1 : s v o = ∑ i, if i = o then s v i else 0 := by simp
    rw [h1]
    unfold gain
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    simp only [s']
    by_cases h2 : i.val = 0
    · have h3 : i = o := Fin.ext h2
      rw [if_pos (Or.inl h2),if_pos h3,if_neg (fun h' => h'.1 h2),h2]; simp
    · have h3 : i ≠ o := fun h' => h2 (by rw [h'])
      rw [if_neg h3]
      by_cases h4 : P v i ∈ G
      · rw [if_pos (Or.inr h4),if_pos ⟨h2,h4⟩]; simp
      · rw [if_neg (by tauto),if_neg (fun h' => h4 h'.2)]; simp
  have hbad : ∑ v ∈ univ.filter (fun v => ¬1-ε < gain (s v)), s v o ≤ ε*N := by
    have h1 : ∑ v ∈ univ.filter (fun v => ¬1-ε < gain (s v)), ε*s v o ≤ ∑ v, (1-gain (s v)) := by
      refine le_trans (sum_le_sum (g:=fun v => 1-gain (s v)) fun v hv => ?_)
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun v _ _ => sub_nonneg.mpr (h.gain_one v))
      have h2 := (mem_filter.mp hv).2
      have h3 : s v o ≤ 1 := by
        refine le_trans ?_ (h.gain_one v)
        refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun i : Fin k => s v i/((i.val:ℝ)+1))
          (fun i _ => div_nonneg (h.low v i) (by positivity)) (mem_univ o))
        simp [ho]
      nlinarith
    rw [← mul_sum,sum_sub_distrib] at h1
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h1
    refine le_of_mul_le_mul_left ?_ hε
    linarith
  have hsplit := sum_filter_add_sum_filter_not univ (fun v => 1-ε < gain (s v)) fun v => s v o
  have hp : (∑ v, gain (s' v)-∑ a, z' a)/N ≤ profit := le_csSup profits_bounded ⟨k,N,P,z',s',hN,hlate,rfl⟩
  refine le_trans ?_ hp
  rw [le_div_iff₀ hN']
  have hε2 : ε^2*N ≤ ε*N := by gcongr; nlinarith
  linarith

/-- The end of the plateau is one minus the largest profit of lists that start at rank two. -/
theorem edge_eq : edge = 1-profit := by
  refine le_antisymm (by linarith [profit_le]) ?_
  by_contra hn
  rw [not_le] at hn
  obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min ((1-profit-edge)/3) (1/2) from
    lt_min (by linarith) (by norm_num))
  have h3 := h2.trans_le (min_le_left _ _)
  have h4 := h2.trans_le (min_le_right _ _)
  obtain ⟨_,⟨k,N,P,z,s,hN,h,rfl⟩,h5⟩ := exists_lt_of_lt_csSup
    (s:=returns edge) ⟨_,returns_zero edge_pos.le⟩ (show 1-ε^2 < sSup (returns edge) by
      change _ < share edge
      rw [edge_attains]; have : 0 < ε^2 := by positivity
      linarith)
  rw [lt_div_iff₀ (Nat.cast_pos.mpr hN)] at h5
  have h6 := h.late hN h1 h4 h5.le
  linarith

#print axioms JointRanks.Templates.edge_eq
end JointRanks.Templates
