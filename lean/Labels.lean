import Design
import Solo
import SizeElection

/-! Electorates given by one label per group and voter. Known frequencies of the labels bound
the cost from below, and one lottery serves every electorate with the same tables. -/
noncomputable section
namespace JointRanks.Predict
open Finset Equiv JointRanks.Reading JointRanks.Rankings JointRanks.Templates JointRanks.Rare
open JointRanks.Size (even even_agrees)
variable {k f m n d : ℕ} {H : Fin k → Type} [∀ i, AddCommGroup (H i)] [∀ i, Fintype (H i)]
    [∀ i, DecidableEq (H i)]

/-- The lower bound from weighted utilities, for one electorate. -/
theorem solo_columns {Θ : Type} [Fintype Θ] (hn : 0 < n) {R : Fin n → Ballot m}
    {u : Θ → Fin n → Fin m → ℝ} (hu : ∀ θ v, agrees (R v) (u θ v)) (a : Θ → Fin m) {z : Θ → ℝ}
    (hz : ∀ θ, 0 ≤ z θ) {W F : ℝ} (hW : ∀ c, ∑ θ, z θ*∑ v, u θ v c ≤ W) (hF : F ∈ soloFactors R) :
    ∑ θ, z θ*∑ v, u θ v (a θ) ≤ F*W := by
  obtain ⟨hF0,q,hq,h3⟩ := hF
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have h4 (θ) : ∑ v, u θ v (a θ) ≤ F*∑ c, q c*∑ v, u θ v c := by
    have h5 := h3 (u θ) (hu θ) (a θ)
    simp only [welfare,mul_div_assoc'] at h5
    rw [← sum_div,mul_div_assoc'] at h5
    exact (div_le_div_iff_of_pos_right hn').mp h5
  calc _ ≤ ∑ θ, z θ*(F*∑ c, q c*∑ v, u θ v c) :=
        sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h4 θ) (hz θ)
    _ = F*∑ c, q c*∑ θ, z θ*∑ v, u θ v c := by
        simp only [mul_sum (s:=(univ : Finset (Fin m)))]
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum,mul_sum]
        exact sum_congr rfl fun θ _ => by ring
    _ ≤ F*∑ c, q c*W := mul_le_mul_of_nonneg_left
        (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hW c) (hq.1 c)) hF0
    _ = F*W := by rw [← sum_mul,hq.2,one_mul]

section
variable {pos : Names H f ≃ Fin m}

omit [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
/-- The unchosen names of the groups come last. -/
theorem group_late (hpos : ∀ i, (pos (.inl ⟨i,0⟩)).val = i.val)
    (hfill : ∀ g : Fin f, (pos (.inr g)).val = k+g.val) {i : Fin k} {a : H i} (ha : a ≠ 0) :
    k+f ≤ (pos (.inl ⟨i,a⟩)).val := by
  by_contra hc
  push Not at hc
  rcases lt_or_ge (pos (.inl ⟨i,a⟩)).val k with h | h
  · have h1 : pos (.inl ⟨i,a⟩) = pos (.inl ⟨⟨_,h⟩,0⟩) := Fin.ext (hpos ⟨_,h⟩).symm
    have h2 := Sum.inl.inj (pos.injective h1)
    obtain ⟨h3,h4⟩ := Sigma.mk.inj_iff.mp h2
    generalize (⟨_,h⟩ : Fin k) = j at h3 h4
    subst h3
    exact ha (eq_of_heq h4)
  · have h1 : pos (.inl ⟨i,a⟩) = pos (.inr ⟨(pos (.inl ⟨i,a⟩)).val-k,by omega⟩) :=
      Fin.ext (by rw [hfill]; simp only; omega)
    exact absurd (pos.injective h1) (by simp)

omit [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
theorem slot_group (h : ∀ i, H i) (i : Fin k) (b : H i) :
    (shifted pos h).symm (pos (.inl ⟨i,b⟩)) = pos (.inl ⟨i,-h i+b⟩) := by
  rw [shifted_name]; rfl

omit [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
theorem slot_filler (h : ∀ i, H i) (g : Fin f) :
    (shifted pos h).symm (pos (.inr g)) = pos (.inr g) := by
  rw [shifted_name]; rfl

/-- The number of voters with a given label. -/
def often (h : Fin n → ∀ i, H i) (i : Fin k) (b : H i) : ℕ := (univ.filter fun v => h v i = b).card

omit [(i : Fin k) → AddCommGroup (H i)] in
theorem often_sum (h : Fin n → ∀ i, H i) (i : Fin k) : ∑ b, often h i b = n := by
  unfold often
  have := (card_eq_sum_card_fiberwise (f:=fun v => h v i) (s:=univ) (t:=univ) (by simp)).symm
  rwa [card_univ,Fintype.card_fin] at this

/-- The lower bound for known ballots. The list X weights the comparisons. -/
theorem labels_hard (hpos : ∀ i, (pos (.inl ⟨i,0⟩)).val = i.val)
    (hfill : ∀ g : Fin f, (pos (.inr g)).val = k+g.val) (hk : 0 < k) (hkm : k+f ≤ m) (hn : 0 < n)
    (h : Fin n → ∀ i, H i) {X : Fin k → ℝ} (hX : ∀ i, 0 ≤ X i) {F W : ℝ}
    (hF : F ∈ soloFactors fun v => shifted pos (h v))
    (h1 : n*((∑ i, X i*Fintype.card (H i))/((k+f:ℕ):ℝ)) ≤ W)
    (h2 : ∀ i b, (often h i b:ℝ)*(later X i+(∑ i, X i*Fintype.card (H i))/((k+f:ℕ):ℝ)) ≤ W) :
    n*Rankings.gain X ≤ F*W := by
  classical
  have hkf : (0:ℝ) < ((k+f:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  let l (θ : Σ i, H i) (v : Fin n) : ℕ := if h v θ.1 = θ.2 then θ.1.val+1 else k+f
  have hl (θ v) : 0 < l θ v ∧ l θ v ≤ k+f := by
    have := θ.1.isLt
    simp only [l]; split <;> constructor <;> omega
  have hsum (g : (Σ i, H i) → ℝ) : ∑ θ, g θ = ∑ i, ∑ b, g ⟨i,b⟩ := Fintype.sum_sigma _
  have hshort (v : Fin n) (y : Fin k → ℝ) :
      ∑ i, ∑ b, X i*((if h v i = b then y i else 0)+1/((k+f:ℕ):ℝ)) =
        ∑ i, X i*y i+(∑ i, X i*Fintype.card (H i))/((k+f:ℕ):ℝ) := by
    rw [sum_div,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum,sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,card_univ,nsmul_eq_mul]
    ring
  have key := solo_columns hn (R:=fun v => shifted pos (h v))
    (u:=fun (θ : Σ i, H i) v => even (l θ v) (shifted pos (h v)))
    (fun θ v => even_agrees (hl θ v).1 ((hl θ v).2.trans hkm) _) (fun θ => pos (.inl θ))
    (z:=fun θ => X θ.1) (fun θ => hX _) (W:=W) (fun c => ?_) hF
  · refine le_trans ?_ key
    rw [hsum]
    unfold Rankings.gain
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h3 (b : H i) : (often h i b:ℝ)*(1/((i.val:ℝ)+1)) ≤
        ∑ v, even (l ⟨i,b⟩ v) (shifted pos (h v)) (pos (.inl ⟨i,b⟩)) := by
      unfold often
      rw [← nsmul_eq_mul,← sum_const,sum_filter]
      refine sum_le_sum fun v _ => ?_
      split
      · rename_i hv
        have h4 : l ⟨i,b⟩ v = i.val+1 := if_pos hv
        unfold even
        rw [h4,slot_group,hv,neg_add_cancel,hpos,if_pos (Nat.lt_succ_self _)]
        push_cast; exact le_rfl
      · unfold even; split <;> positivity
    dsimp only
    rw [← mul_sum]
    calc (n:ℝ)*(X i/((i.val:ℝ)+1)) = X i*∑ b, (often h i b:ℝ)*(1/((i.val:ℝ)+1)) := by
          rw [← sum_mul,← Nat.cast_sum,often_sum]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => h3 b) (hX i)
  · obtain ⟨s,rfl⟩ := pos.surjective c
    simp only [mul_sum]
    rw [sum_comm]
    rcases s with ⟨i',b'⟩ | g
    · have h3 (v) : ∑ θ : Σ i, H i, X θ.1*even (l θ v) (shifted pos (h v)) (pos (.inl ⟨i',b'⟩)) ≤
          if h v i' = b' then later X i'+(∑ i, X i*Fintype.card (H i))/((k+f:ℕ):ℝ) else 0 := by
        rw [hsum]
        split
        · rename_i hv
          have h4 := hshort v fun i => if i' ≤ i then 1/((i.val:ℝ)+1) else 0
          have h5 : ∑ i, X i*(if i' ≤ i then 1/((i.val:ℝ)+1) else 0) = later X i' := by
            unfold later
            exact sum_congr rfl fun i _ => by split <;> ring
          rw [h5] at h4
          rw [← h4]
          refine sum_le_sum fun i _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hX i)
          unfold even
          rw [slot_group,hv,neg_add_cancel,hpos]
          by_cases hb : h v i = b
          · have h6 : l ⟨i,b⟩ v = i.val+1 := if_pos hb
            rw [h6,if_pos hb]
            by_cases hi : i' ≤ i
            · rw [if_pos (Nat.lt_succ_of_le (Fin.le_def.mp hi)),if_pos hi]
              push_cast
              have : 0 ≤ 1/((k:ℝ)+f) := by positivity
              linarith
            · rw [if_neg (fun hc => hi (Fin.le_def.mpr (Nat.le_of_lt_succ hc))),if_neg hi,zero_add]
              positivity
          · have h6 : l ⟨i,b⟩ v = k+f := if_neg hb
            rw [h6,if_neg hb,zero_add]
            split
            · exact le_rfl
            · positivity
        · rename_i hv
          refine (sum_eq_zero fun i _ => sum_eq_zero fun b _ => ?_).le
          have h4 : -h v i'+b' ≠ 0 := fun hc => hv (by rwa [neg_add_eq_zero] at hc)
          unfold even
          rw [slot_group,if_neg,mul_zero]
          have := group_late hpos hfill h4
          have := (hl ⟨i,b⟩ v).2
          omega
      refine (sum_le_sum fun v _ => h3 v).trans ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact h2 i' b'
    · have h3 (v) : ∑ θ : Σ i, H i, X θ.1*even (l θ v) (shifted pos (h v)) (pos (.inr g)) ≤
          (∑ i, X i*Fintype.card (H i))/((k+f:ℕ):ℝ) := by
        rw [hsum]
        have h4 := hshort v fun _ => 0
        simp only [mul_zero,sum_const_zero,zero_add] at h4
        rw [← h4]
        refine sum_le_sum fun i _ => sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (hX i)
        unfold even
        rw [slot_filler,hfill,ite_self,zero_add]
        by_cases hb : h v i = b
        · have h6 : l ⟨i,b⟩ v = i.val+1 := if_pos hb
          rw [h6,if_neg (by have := i.isLt; omega)]
          positivity
        · have h6 : l ⟨i,b⟩ v = k+f := if_neg hb
          rw [h6]
          split
          · exact le_rfl
          · positivity
      refine (sum_le_sum fun v _ => h3 v).trans ?_
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact h1

/-- The mass of the base lottery on each name. -/
def base (pos : Names H f ≃ Fin m) (X : Fin k → ℝ) (c : Fin m) : ℝ := match pos.symm c with
  | .inl ⟨i,_⟩ => X i
  | .inr _ => 0

omit [(i : Fin k) → AddCommGroup (H i)] [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
theorem base_group (X : Fin k → ℝ) (i : Fin k) (b : H i) : base pos X (pos (.inl ⟨i,b⟩)) = X i := by
  simp [base]

omit [(i : Fin k) → AddCommGroup (H i)] [(i : Fin k) → Fintype (H i)] [(i : Fin k) → DecidableEq (H i)] in
theorem base_low {X : Fin k → ℝ} (hX : ∀ i, 0 ≤ X i) (c : Fin m) : 0 ≤ base pos X c := by
  unfold base; split
  · exact hX _
  · exact le_rfl

omit [(i : Fin k) → AddCommGroup (H i)] [(i : Fin k) → DecidableEq (H i)] in
theorem base_sum (X : Fin k → ℝ) : ∑ c, base pos X c = ∑ i, X i*Fintype.card (H i) := by
  rw [← Equiv.sum_comp pos,Fintype.sum_sum_type,Fintype.sum_sigma]
  have h1 (g : Fin f) : base pos X (pos (.inr g)) = 0 := by simp [base]
  simp only [base_group,h1,sum_const_zero,add_zero,sum_const,card_univ,nsmul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

omit [(i : Fin k) → Fintype (H i)] in
/-- Every electorate with the same tables has the names of group i at place i. -/
theorem same_group (hpos : ∀ i, (pos (.inl ⟨i,0⟩)).val = i.val) (hkm : k ≤ m) (h1 : 1 ≤ d)
    (hd : d ≤ m) {h : Fin n → ∀ i, H i} {Q : Fin n → Ballot m}
    (hQ : Agree (tableStats m d) (fun v => shifted pos (h v)) Q) (i : Fin k) :
    (∀ v, ∃ b, Q v (i.castLE hkm) = pos (.inl ⟨i,b⟩)) ∧
      ∀ b, (univ.filter fun v => Q v (i.castLE hkm) = pos (.inl ⟨i,b⟩)).card = often h i b := by
  classical
  have h2 (c : Fin m) : (univ.filter fun v => shifted pos (h v) (i.castLE hkm) = c).card =
      (univ.filter fun v => Q v (i.castLE hkm) = c).card := by
    have h3 := seen_same hd hQ (E:={(i.castLE hkm,c)}) (by
      refine (card_image_le).trans ?_
      simpa using h1)
    simpa [matches_] using h3
  constructor
  · intro v
    have h3 : 0 < (univ.filter fun w => Q w (i.castLE hkm) = Q v (i.castLE hkm)).card :=
      card_pos.mpr ⟨v,by simp⟩
    rw [← h2] at h3
    obtain ⟨w,hw⟩ := card_pos.mp h3
    exact ⟨h w i,by rw [← (mem_filter.mp hw).2,shifted_top hpos]⟩
  · intro b
    rw [← h2]
    unfold often
    congr 1
    refine filter_congr fun v _ => ?_
    rw [shifted_top hpos]
    simp

/-- One lottery for every electorate with the same tables. -/
theorem labels_rule (hpos : ∀ i, (pos (.inl ⟨i,0⟩)).val = i.val) (hkm : k ≤ m) (h1 : 1 ≤ d)
    (hd : d ≤ m) (hn : 0 < n) (h : Fin n → ∀ i, H i) {X : Fin k → ℝ} (hX : ∀ i, 0 ≤ X i)
    (hs : ∑ i, X i = 1) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ : ∀ i b, (often h i b:ℝ)*((1-∑ j, if j ≤ i then X j else 0)/((i.val:ℝ)+1)) ≤ n*β)
    (hpay : 0 < ∑ i, X i*Fintype.card (H i)) :
    ∃ q : Fin m → ℝ, Reading.lottery q ∧ ∀ Q : Fin n → Ballot m,
      Agree (tableStats m d) (fun v => shifted pos (h v)) Q →
        ∀ u : Fin n → Fin m → ℝ, (∀ v, agrees (Q v) (u v)) →
          ∀ a, welfare u a ≤ (∑ i, X i*Fintype.card (H i)+m*β)*∑ c, q c*welfare u c := by
  classical
  have hm : 0 < m := by omega
  have : NeZero m := ⟨hm.ne'⟩
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  set D := ∑ i, X i*Fintype.card (H i)+m*β with hD
  have hD0 : 0 < D := by have : 0 ≤ m*β := by positivity
                         linarith
  have hy := base_low (pos:=pos) hX
  refine ⟨fun c => (base pos X c+β)/D,⟨fun c => div_nonneg (add_nonneg (hy c) hβ0) hD0.le,?_⟩,
    fun Q hQ u hu a => ?_⟩
  · rw [← sum_div,sum_add_distrib,base_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact div_self hD0.ne'
  have hgrp := same_group hpos hkm h1 hd hQ
  let e (i : Fin k) : ℝ := (1-∑ j, if j ≤ i then X j else 0)/((i.val:ℝ)+1)
  have hpart (i : Fin k) : ∑ j, (if j ≤ i then X j else 0) ≤ 1 := by
    rw [← hs]
    exact sum_le_sum fun j _ => by split; exacts [le_rfl,hX j]
  have he (i) : 0 ≤ e i := div_nonneg (sub_nonneg.mpr (hpart i)) (by positivity)
  have hsofar (v) (p : ℕ) (hp : p < m) : ∑ j : Fin k, (if j.val ≤ p then X j else 0) ≤
      collected (ranked (Q v) (base pos X)) (p+1) := by
    unfold collected
    have h3 : ∑ j : Fin k, (if j.val ≤ p then X j else 0) =
        ∑ j : Fin k, if j.val ≤ p then ranked (Q v) (base pos X) j.val else 0 := by
      refine sum_congr rfl fun j _ => ?_
      obtain ⟨b,hb⟩ := (hgrp j).1 v
      have h4 : JointRanks.pos m j.val = j.castLE hkm := Fin.ext (pos_val (j.isLt.trans_le hkm))
      rw [ranked,h4,hb,base_group]
    rw [h3,← sum_range fun j => if j ≤ p then ranked (Q v) (base pos X) j else 0,← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => hy _
    have := (mem_filter.mp hj).2
    exact mem_range.mpr (by omega)
  have hvoter (v) : u v a-∑ c, base pos X c*u v c ≤
      ∑ i : Fin k, if Q v (i.castLE hkm) = a then e i else 0 := by
    refine (ballot_shortfall (hu v) hy a).trans ?_
    set p := (Q v).symm a with hp
    have hpos0 : 0 ≤ ∑ i : Fin k, if Q v (i.castLE hkm) = a then e i else 0 :=
      sum_nonneg fun i _ => by split; exacts [he i,le_rfl]
    have h3 := hsofar v p.val p.isLt
    rcases lt_or_ge p.val k with h4 | h4
    · refine le_trans ?_ (single_le_sum (f:=fun i : Fin k => if Q v (i.castLE hkm) = a then e i else 0)
        (fun i _ => by split; exacts [he i,le_rfl]) (mem_univ ⟨p.val,h4⟩))
      have h5 : (⟨p.val,h4⟩ : Fin k).castLE hkm = p := rfl
      rw [h5,if_pos (by rw [hp,Equiv.apply_symm_apply])]
      refine div_le_div_of_nonneg_right (max_le ?_ (sub_nonneg.mpr (hpart _))) (by positivity)
      exact sub_le_sub_left h3 1
    · have h5 : ∑ j : Fin k, (if j.val ≤ p.val then X j else 0) = 1 := by
        rw [← hs]
        exact sum_congr rfl fun j _ => if_pos (by have := j.isLt; omega)
      rw [h5] at h3
      rw [max_eq_right (by linarith),zero_div]
      exact hpos0
  have hsum : ∑ v, ∑ i : Fin k, (if Q v (i.castLE hkm) = a then e i else 0) ≤ n*β := by
    rw [sum_comm]
    have h3 (i : Fin k) : ∑ v, (if Q v (i.castLE hkm) = a then e i else 0) =
        ((univ.filter fun v => Q v (i.castLE hkm) = a).card:ℝ)*e i := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    simp only [h3]
    obtain ⟨s,rfl⟩ := pos.surjective a
    rcases s with ⟨i₀,b⟩ | g
    · rw [sum_eq_single i₀]
      · rw [(hgrp i₀).2 b]; exact hβ i₀ b
      · intro i _ hi
        rw [filter_eq_empty_iff.mpr,card_empty,Nat.cast_zero,zero_mul]
        intro v _ hv
        obtain ⟨b',hb'⟩ := (hgrp i).1 v
        rw [hb'] at hv
        exact hi (Sigma.mk.inj_iff.mp (Sum.inl.inj (pos.injective hv))).1
      · simp
    · rw [sum_eq_zero]
      · positivity
      intro i _
      rw [filter_eq_empty_iff.mpr,card_empty,Nat.cast_zero,zero_mul]
      intro v _ hv
      obtain ⟨b',hb'⟩ := (hgrp i).1 v
      rw [hb'] at hv
      exact absurd (pos.injective hv) (by simp)
  have htot : ∑ c, ∑ v, u v c = n := by
    rw [sum_comm]
    simp only [(hu _).2.1]
    simp
  have hmain : ∑ v, u v a ≤ ∑ c, (base pos X c+β)*∑ v, u v c := by
    have h3 := (sum_le_sum fun v (_ : v ∈ univ) => hvoter v).trans hsum
    rw [sum_sub_distrib,sum_comm] at h3
    simp only [← mul_sum] at h3
    simp only [add_mul,sum_add_distrib]
    rw [← mul_sum,htot]
    linarith
  have hD1 (c) : D*((base pos X c+β)/D*welfare u c) = (base pos X c+β)*(∑ v, u v c)/n := by
    unfold welfare
    field_simp
  rw [mul_sum]
  simp only [hD1]
  rw [← sum_div]
  exact div_le_div_of_nonneg_right hmain hn'.le

end

#print axioms JointRanks.Predict.labels_hard
#print axioms JointRanks.Predict.labels_rule
end JointRanks.Predict
