import Trades
import Mathlib.Analysis.MeanInequalities

/-! Predicting the first k names from the tables of order d. The least count of a pattern on
d positions bounds the count of a word. The projection inequality bounds the sum of these
least counts by n^(k/d), so the normalized counts overlap with the true law by n^(-(k-d)/d). -/
noncomputable section
namespace JointRanks.Predict
open Finset Real

/-- Hölder's inequality with r equal weights. -/
theorem equal_holder {β J : Type} [Fintype β] (t : Finset J) (g : J → β → ℝ)
    (hg : ∀ j b, 0 ≤ g j b) {r : ℕ} (hr : 0 < r) (ht : t.card = r) :
    ∑ b, ∏ j ∈ t, g j b^(1/(r:ℝ)) ≤ ∏ j ∈ t, (∑ b, g j b)^(1/(r:ℝ)) := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hp : 0 < 1/(r:ℝ) := by positivity
  by_cases h0 : ∃ j ∈ t, ∑ b, g j b = 0
  · obtain ⟨j,hj,h⟩ := h0
    have h1 (b) : g j b = 0 := (sum_eq_zero_iff_of_nonneg fun b _ => hg j b).mp h b (mem_univ b)
    refine le_trans (sum_eq_zero fun b _ => prod_eq_zero hj ?_).le
      (prod_nonneg fun j _ => rpow_nonneg (sum_nonneg fun b _ => hg j b) _)
    rw [h1,zero_rpow hp.ne']
  push Not at h0
  have hG (j) (hj : j ∈ t) : 0 < ∑ b, g j b :=
    (sum_nonneg fun b _ => hg j b).lt_of_ne (h0 j hj).symm
  have h1 (b) : ∏ j ∈ t, g j b^(1/(r:ℝ)) ≤
      (∏ j ∈ t, (∑ b, g j b)^(1/(r:ℝ)))*∑ j ∈ t, 1/(r:ℝ)*(g j b/∑ b, g j b) := by
    have h2 := geom_mean_le_arith_mean_weighted t (fun _ => 1/(r:ℝ)) (fun j => g j b/∑ b, g j b)
      (fun _ _ => hp.le) (by rw [sum_const,ht,nsmul_eq_mul,mul_one_div_cancel hr'.ne'])
      fun j hj => div_nonneg (hg j b) (hG j hj).le
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2
      (prod_nonneg fun j _ => rpow_nonneg (sum_nonneg fun b _ => hg j b) _))
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    rw [← mul_rpow (hG j hj).le (div_nonneg (hg j b) (hG j hj).le),mul_div_cancel₀ _ (hG j hj).ne']
  refine (sum_le_sum fun b _ => h1 b).trans (le_of_eq ?_)
  rw [← mul_sum,sum_comm]
  have h3 : ∑ j ∈ t, ∑ b, 1/(r:ℝ)*(g j b/∑ b, g j b) = 1 := by
    have h4 (j) (hj : j ∈ t) : ∑ b, 1/(r:ℝ)*(g j b/∑ b, g j b) = 1/(r:ℝ) := by
      rw [← mul_sum,← sum_div,div_self (hG j hj).ne',mul_one]
    rw [sum_congr rfl h4,sum_const,ht,nsmul_eq_mul,mul_one_div_cancel hr'.ne']
  rw [h3,mul_one]

section
variable {α V : Type} [Fintype α] [DecidableEq α] [Fintype V] {k : ℕ}

/-- The number of voters whose word agrees with x on the positions in I. -/
def seen (w : V → Fin k → α) (I : Finset (Fin k)) (x : Fin k → α) : ℕ :=
  (univ.filter fun v => ∀ i ∈ I, w v i = x i).card

/-- The projection inequality for counts. Every position lies in exactly r of the sets. -/
theorem cover_bound {J : Type} [Fintype J] {r : ℕ} (hr : 0 < r) (w : V → Fin k → α)
    (I : J → Finset (Fin k)) (hI : ∀ i, (univ.filter fun j => i ∈ I j).card = r) :
    ∑ x : Fin k → α, ∏ j, (seen w (I j) x:ℝ)^(1/(r:ℝ)) ≤
      ((Fintype.card V:ℝ)^(1/(r:ℝ)))^(Fintype.card J) := by
  classical
  induction k with
  | zero =>
    have h (j) (x : Fin 0 → α) : seen w (I j) x = Fintype.card V := by
      unfold seen
      rw [filter_true_of_mem fun v _ i => i.elim0]; rfl
    simp only [h,prod_const,card_univ]
    simp
  | succ k ih =>
    let w' (v : V) (i : Fin k) : α := w v i.succ
    let I' (j : J) : Finset (Fin k) := univ.filter fun i => i.succ ∈ I j
    refine le_trans ?_ (ih w' I' fun i => by simpa [I'] using hI i.succ)
    let T := univ.filter fun j => (0 : Fin (k+1)) ∈ I j
    have hall (j : J) (a : α) (y : Fin k → α) (v : V) :
        (∀ i ∈ I j, w v i = (Fin.cons a y : Fin (k+1) → α) i) ↔
          (0 ∈ I j → w v 0 = a) ∧ ∀ i ∈ I' j, w' v i = y i := by
      rw [Fin.forall_fin_succ]
      simp [I',w']
    have hout (j : J) (hj : j ∉ T) (a : α) (y : Fin k → α) :
        seen w (I j) (Fin.cons a y : Fin (k+1) → α) = seen w' (I' j) y := by
      have h0 : (0 : Fin (k+1)) ∉ I j := by simpa [T] using hj
      unfold seen
      congr 1
      refine filter_congr fun v _ => ?_
      rw [hall]
      exact and_iff_right fun h => absurd h h0
    have hin (j : J) (hj : j ∈ T) (y : Fin k → α) :
        ∑ a, seen w (I j) (Fin.cons a y : Fin (k+1) → α) = seen w' (I' j) y := by
      have h0 : (0 : Fin (k+1)) ∈ I j := by simpa [T] using hj
      unfold seen
      rw [card_eq_sum_card_fiberwise (f:=fun v => w v 0) (t:=univ) (by simp)]
      refine sum_congr rfl fun a _ => ?_
      rw [filter_filter]
      congr 1
      refine filter_congr fun v _ => ?_
      rw [hall]
      constructor
      · exact fun h => ⟨h.2,h.1 h0⟩
      · exact fun h => ⟨fun _ => h.2,h.1⟩
    rw [← (Fin.consEquiv fun _ : Fin (k+1) => α).sum_comp,Fintype.sum_prod_type,sum_comm]
    refine sum_le_sum fun y _ => ?_
    have hsplit (a : α) : ∏ j, (seen w (I j) (Fin.consEquiv (fun _ : Fin (k+1) => α) (a,y)):ℝ)^(1/(r:ℝ)) =
        (∏ j ∈ T, (seen w (I j) (Fin.cons a y : Fin (k+1) → α):ℝ)^(1/(r:ℝ)))*
          ∏ j ∈ Tᶜ, (seen w' (I' j) y:ℝ)^(1/(r:ℝ)) := by
      rw [← prod_mul_prod_compl T]
      congr 1
      exact prod_congr rfl fun j hj => by rw [← hout j (mem_compl.mp hj) a y]; rfl
    simp only [hsplit]
    rw [← sum_mul,← prod_mul_prod_compl T]
    refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun j _ => by positivity)
    refine (equal_holder T (fun j a => (seen w (I j) (Fin.cons a y : Fin (k+1) → α):ℝ))
      (fun _ _ => Nat.cast_nonneg _) hr (hI 0)).trans (le_of_eq ?_)
    refine prod_congr rfl fun j hj => ?_
    rw [← hin j hj y]
    push_cast
    rfl

/-- The least count of a pattern on at most d positions. -/
def least (w : V → Fin k → α) (d : ℕ) (x : Fin k → α) : ℕ :=
  (univ.filter fun I : Finset (Fin k) => I.card ≤ d).inf' ⟨∅,by simp⟩ fun I => seen w I x

/-- The number of voters with word x. -/
def exact (w : V → Fin k → α) (x : Fin k → α) : ℕ := (univ.filter fun v => w v = x).card

omit [Fintype α] in
theorem least_le (w : V → Fin k → α) {d : ℕ} (x : Fin k → α) {I : Finset (Fin k)} (hI : I.card ≤ d) :
    least w d x ≤ seen w I x := inf'_le _ (by simpa using hI)

omit [Fintype α] in
theorem exact_least (w : V → Fin k → α) (d : ℕ) (x : Fin k → α) : exact w x ≤ least w d x := by
  refine le_inf' _ _ fun I _ => card_le_card fun v hv => ?_
  rw [mem_filter] at hv ⊢
  exact ⟨mem_univ v,fun i _ => by rw [hv.2]⟩

theorem exact_sum (w : V → Fin k → α) : ∑ x, exact w x = Fintype.card V := by
  unfold exact
  rw [← card_eq_sum_card_fiberwise (f:=w) (t:=univ) (by simp)]
  rfl

theorem least_sum (w : V → Fin k → α) {d : ℕ} (hd : 0 < d) (hdk : d ≤ k) :
    ((∑ x, least w d x : ℕ):ℝ) ≤ (Fintype.card V:ℝ)^((k:ℝ)/d) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hcard : (univ.filter fun e : Fin k => e.val < d).card = d := by
    rw [Fin.card_filter_val_lt,min_eq_right hdk]
  let I (j : Fin k) : Finset (Fin k) := univ.filter fun i => (i-j).val < d
  have hI1 (j) : (I j).card = d := by
    rw [← hcard,← card_map (Equiv.subRight j).toEmbedding]
    congr 1
    ext e
    simp only [I,mem_map_equiv,mem_filter,mem_univ,true_and,Equiv.subRight_symm_apply,
      add_sub_cancel_right]
  have hI2 (i) : (univ.filter fun j => i ∈ I j).card = d := by
    rw [← hcard,← card_map (Equiv.subLeft i).toEmbedding]
    congr 1
    ext e
    simp only [I,mem_map_equiv,mem_filter,mem_univ,true_and,Equiv.subLeft_symm_apply]
    simp
  have h := cover_bound hd w I hI2
  rw [Fintype.card_fin,← rpow_natCast,← rpow_mul (Nat.cast_nonneg _)] at h
  rw [show (k:ℝ)/d = 1/(d:ℝ)*k by ring]
  refine le_trans ?_ h
  push_cast
  refine sum_le_sum fun x _ => ?_
  rcases Nat.eq_zero_or_pos (least w d x) with h0 | h0
  · rw [h0,Nat.cast_zero]
    exact prod_nonneg fun j _ => by positivity
  · have h1 : (1:ℝ) ≤ least w d x := Nat.one_le_cast.mpr h0
    calc (least w d x:ℝ) = (least w d x:ℝ)^(1:ℝ) := (rpow_one _).symm
      _ ≤ (least w d x:ℝ)^(1/(d:ℝ)*k) := by
          refine rpow_le_rpow_of_exponent_le h1 ?_
          rw [one_div_mul_eq_div,one_le_div hd']; exact Nat.cast_le.mpr hdk
      _ = ∏ _j : Fin k, (least w d x:ℝ)^(1/(d:ℝ)) := by
          rw [prod_const,card_univ,Fintype.card_fin,← rpow_natCast,← rpow_mul (by positivity)]
      _ ≤ _ := prod_le_prod (fun j _ => by positivity) fun j _ =>
          rpow_le_rpow (by positivity) (Nat.cast_le.mpr (least_le w x (hI1 j).le)) (by positivity)

/-- A probability law. -/
def Law {X : Type} [Fintype X] (p : X → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The overlap, one minus the total variation distance. -/
def overlap {X : Type} [Fintype X] (p q : X → ℝ) : ℝ := ∑ x, min (p x) (q x)

/-- The true law of the words. -/
def freq (w : V → Fin k → α) (x : Fin k → α) : ℝ := exact w x/(Fintype.card V:ℝ)

/-- The prediction, restricted to a set A of possible words. -/
def guess (w : V → Fin k → α) (d : ℕ) (A : Finset (Fin k → α)) (x : Fin k → α) : ℝ :=
  if x ∈ A then least w d x/((∑ y ∈ A, least w d y : ℕ):ℝ) else 0

variable {w : V → Fin k → α} {d : ℕ} {A : Finset (Fin k → α)}

omit [Fintype α] in
theorem least_large (hA : ∀ v, w v ∈ A) : Fintype.card V ≤ ∑ y ∈ A, least w d y := by
  classical
  have h : Fintype.card V = ∑ y ∈ A, exact w y := by
    unfold exact
    rw [← card_eq_sum_card_fiberwise (f:=w) (t:=A) (fun v _ => hA v)]
    rfl
  rw [h]
  exact sum_le_sum fun y _ => exact_least w d y

theorem guess_law [Nonempty V] (hA : ∀ v, w v ∈ A) : Law (guess w d A) := by
  have h0 : (0:ℝ) < (∑ y ∈ A, least w d y : ℕ) :=
    Nat.cast_pos.mpr (Fintype.card_pos.trans_le (least_large hA))
  refine ⟨fun x => ?_,?_⟩
  · unfold guess; split <;> positivity
  · unfold guess
    rw [sum_ite_mem,univ_inter,← sum_div,← Nat.cast_sum,div_self h0.ne']

theorem guess_overlap [Nonempty V] (hd : 0 < d) (hdk : d ≤ k) (hA : ∀ v, w v ∈ A) :
    (Fintype.card V:ℝ)^(-(((k:ℝ)-d)/d)) ≤ overlap (guess w d A) (freq w) := by
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have hn' : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
  have hn1 : (1:ℝ) ≤ Fintype.card V := Nat.one_le_cast.mpr hn
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h0 : (0:ℝ) < (∑ y ∈ A, least w d y : ℕ) := Nat.cast_pos.mpr (hn.trans_le (least_large hA))
  have h1 : ((∑ y ∈ A, least w d y : ℕ):ℝ) ≤ (Fintype.card V:ℝ)^((k:ℝ)/d) :=
    (Nat.cast_le.mpr (sum_le_sum_of_subset (subset_univ A))).trans (least_sum w hd hdk)
  set e := -(((k:ℝ)-d)/d) with he
  have he0 : e ≤ 0 := by
    rw [he,neg_nonpos]
    exact div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hdk)) hd'.le
  have h2 : (Fintype.card V:ℝ)^e ≤ 1 := rpow_le_one_of_one_le_of_nonpos hn1 he0
  have h3 : (Fintype.card V:ℝ)^((k:ℝ)/d)*(Fintype.card V:ℝ)^e = Fintype.card V := by
    rw [← rpow_add hn']
    have : (k:ℝ)/d+e = 1 := by rw [he]; field_simp; ring
    rw [this,rpow_one]
  have h4 (x) : freq w x*(Fintype.card V:ℝ)^e ≤ min (guess w d A x) (freq w x) := by
    have h5 : 0 ≤ freq w x := by unfold freq; positivity
    refine le_min ?_ (mul_le_of_le_one_right h5 h2)
    by_cases hx : x ∈ A
    · rw [guess,if_pos hx,le_div_iff₀ h0]
      calc _ ≤ freq w x*(Fintype.card V:ℝ)^e*(Fintype.card V:ℝ)^((k:ℝ)/d) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = freq w x*((Fintype.card V:ℝ)^((k:ℝ)/d)*(Fintype.card V:ℝ)^e) := by ring
        _ = exact w x := by rw [h3,freq,div_mul_cancel₀ _ hn'.ne']
        _ ≤ _ := Nat.cast_le.mpr (exact_least w d x)
    · have h6 : exact w x = 0 := by
        unfold exact
        rw [card_eq_zero,filter_eq_empty_iff]
        rintro v _ rfl
        exact hx (hA v)
      rw [freq,h6,guess,if_neg hx]
      simp
  have h7 : ∑ x, freq w x = 1 := by
    unfold freq
    rw [← sum_div,← Nat.cast_sum,exact_sum,div_self hn'.ne']
  calc _ = ∑ x, freq w x*(Fintype.card V:ℝ)^e := by rw [← sum_mul,h7,one_mul]
    _ ≤ _ := sum_le_sum fun x _ => h4 x

end

/-- Forgetting part of the outcome cannot lower the overlap. -/
theorem overlap_map {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (g : X → Y) (p q : X → ℝ) :
    overlap p q ≤ overlap (fun y => ∑ x with g x = y, p x) fun y => ∑ x with g x = y, q x := by
  unfold overlap
  rw [← sum_fiberwise univ g]
  exact sum_le_sum fun y _ => le_min (sum_le_sum fun x _ => min_le_left _ _)
    (sum_le_sum fun x _ => min_le_right _ _)

#print axioms JointRanks.Predict.cover_bound
#print axioms JointRanks.Predict.guess_overlap
#print axioms JointRanks.Predict.overlap_map
end JointRanks.Predict
