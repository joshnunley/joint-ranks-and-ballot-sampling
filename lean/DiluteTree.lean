import DiluteRepeat
import DiluteGain

/-! Every adaptive procedure elects the distinguished name with a chance of
order 1/K on average. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p ρ : ℝ} {limit : Asked T (L+o) → Prop} {d x : ℕ}

/-- Averages for a random rule under any law of the draws. -/
theorem random_fold (hh : h ≤ L) (r : Rule T (L+o) limit) (μ : Perm (Fin L) → ℝ)
    (g : (Fin (L+o) → ℝ) → ℝ)
    (hg : ∀ v : r.Seed → ℝ, ∀ f : r.Seed → Fin (L+o) → ℝ,
      g (fun c => ∑ s, v s * f s c) = ∑ s, v s * g (f s)) :
    sampled μ (fun x => g (r.output fun j => ballot hh (x j))) =
      ∑ s, r.weight s * fold hh (fun S q => (∏ j, chance μ (S j)) * g q) (r.tree s)
        (fun _ => ∅) := by
  have h1 (x : Fin T → Perm (Fin L)) : g (r.output fun j => ballot hh (x j)) =
      ∑ s, r.weight s * g ((r.tree s).run fun j => ballot hh (x j)) :=
    hg r.weight fun s => (r.tree s).run fun j => ballot hh (x j)
  simp only [h1]
  rw [sampled_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sampled_mul]
  congr 1
  rw [← process]
  refine congrArg _ (funext fun x => ?_)
  have : fits (fun _ => ∅ : History T L) x = 1 := by
    unfold fits
    exact prod_eq_one fun j _ => if_pos fun e he => absurd he (notMem_empty e)
  rw [this,one_mul]

/-- Chance of the two exceptions. -/
def exception (L K T d x : ℕ) (p ρ z : ℝ) : ℝ :=
  (1/2)^(x+1) * (1+ρ)^(T*d) * (1+p)^T +
    T * (p * (1/z^2 * ((1+z*(T*d:ℕ)*(1/(((L-K:ℕ):ℝ)-d)))^d *
      (1+z*d*(1/(((L-K:ℕ):ℝ)-d)))^(T*d))))

/-- Few hidden names are seen and every list with a has at most one shared companion. -/
def Plain (A : Finset (Fin L)) (a : Fin L) (x : ℕ) (N : Fin T → Finset (Fin L)) : Prop :=
  ∑ j, (N j ∩ A).card ≤ x ∧ ∀ j, a ∈ N j → (repeats N a j).card ≤ 1

open Classical in
theorem exceptions (hs : Dilute L K h p ρ) (hclosed : Closed limit)
    (hd : ∀ R, limit R → ∀ j, (R j).card ≤ d) (hdL : d < L-K) {A : Finset (Fin L)}
    (hA : A.card = K) {a : Fin L} (ha : a ∈ A) {z : ℝ} (hz : 1 ≤ z)
    (t : Tree T (L+o)) (ht : t.legal limit fun _ => ∅) :
    fold hs.le (fun S _ => veilFlat p ρ h A a S * if Plain A a x (seen h S) then 0 else 1) t
      (fun _ => ∅) ≤ exception L K T d x p ρ z := by
  have hv (S : History T L) : 0 ≤ veilFlat p ρ h A a S :=
    flatWeight_nonneg (fun _ => (veil_steady hs ha).nonneg) S
  have h1 : fold hs.le (fun S _ => veilFlat p ρ h A a S *
      if Plain A a x (seen h S) then 0 else 1) t (fun _ => ∅) ≤
      fold hs.le (fun S _ => veilFlat p ρ h A a S *
          (if ∑ j, (seen h S j ∩ A).card ≤ x then 0 else 1) +
        ∑ j : Fin T, veilFlat p ρ h A a S * if Twice a j (seen h S) then 1 else 0) t (fun _ => ∅) := by
    refine fold_mono (limit:=limit) (fun R S q _ _ _ => ?_) t _ _ ht (within_empty _)
    have h2 : 0 ≤ ∑ j : Fin T, veilFlat p ρ h A a S * if Twice a j (seen h S) then 1 else 0 :=
      sum_nonneg fun j _ => mul_nonneg (hv S) (by split <;> norm_num)
    have h3 : 0 ≤ veilFlat p ρ h A a S * (if ∑ j, (seen h S j ∩ A).card ≤ x then 0 else 1) :=
      mul_nonneg (hv S) (by split <;> norm_num)
    by_cases hg : Plain A a x (seen h S)
    · rw [if_pos hg,mul_zero]; linarith
    rw [if_neg hg,mul_one]
    by_cases hx : ∑ j, (seen h S j ∩ A).card ≤ x
    · have h4 : ∃ j, Twice a j (seen h S) := by
        by_contra e
        push Not at e
        refine hg ⟨hx,fun j hj => ?_⟩
        by_contra h5
        exact e j ⟨hj,by omega⟩
      obtain ⟨j,hj⟩ := h4
      have h5 := single_le_sum (f:=fun j : Fin T => veilFlat p ρ h A a S *
        if Twice a j (seen h S) then 1 else 0)
        (fun j _ => mul_nonneg (hv S) (by split <;> norm_num)) (mem_univ j)
      simp only [if_pos hj,mul_one] at h5
      linarith
    · rw [if_neg hx,mul_one]; linarith
  refine h1.trans ?_
  rw [fold_add,fold_sum]
  unfold exception
  refine add_le_add (many_hidden hs hclosed hd ha x t ht) ?_
  refine (sum_le_sum fun j _ => twice_shared hs hclosed hd hdL hA ha hz j t ht).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

/-- The comparison at one history. -/
theorem plain_leaf (ht : Thin L K h T d x p ρ) {S : History T L}
    (hS : ∀ j, Consistent (cut h (S j)) → (seen h S j).card ≤ d) (a : Fin L) :
    ∑ A ∈ powersetCard K univ with a ∈ A, veilFlat p ρ h A a S ≤
      2*(1-(x:ℝ)/K)⁻¹ * ∑ A ∈ powersetCard K univ with a ∈ A,
        flatWeight h (fun _ => evenW p ρ A) S +
      ∑ A ∈ powersetCard K univ with a ∈ A, veilFlat p ρ h A a S *
        open Classical in if Plain A a x (seen h S) then 0 else 1 := by
  classical
  have hs := ht.law
  have hx := ht.group
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hω : 0 ≤ (1-(x:ℝ)/K)⁻¹ := by
    have : (x:ℝ)/K < 1 := by rw [div_lt_one hK]; exact_mod_cast (by omega : x < K)
    exact inv_nonneg.mpr (by linarith)
  by_cases hc : ∀ j, Consistent (cut h (S j)) ∧ Consistent (deep h (S j))
  swap
  · push Not at hc
    obtain ⟨j,hj⟩ := hc
    have hj : ¬ (Consistent (cut h (S j)) ∧ Consistent (deep h (S j))) := fun e => hj e.1 e.2
    simp only [veilFlat,flatWeight_zero (j:=j) _ hj,zero_mul,sum_const_zero,mul_zero,add_zero]
    exact le_rfl
  have e1 (w : Finset (Fin L) → ℝ) : flatWeight h (fun _ => w) S =
      (∏ j, w (seen h S j)) * ∏ j, 1/falling L (deep h (S j)).card := by
    unfold flatWeight
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    unfold flatRow
    rw [if_pos (hc j),mul_one_div]; rfl
  set D := ∏ j, 1/falling L (deep h (S j)).card
  have hD : 0 ≤ D := prod_nonneg fun j _ => div_nonneg zero_le_one (falling_nonneg _ _)
  have hE : 0 ≤ ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, evenW p ρ A (seen h S j) :=
    sum_nonneg fun A _ => prod_nonneg fun j _ => even_nonneg hs A _
  have h1 : ∑ A ∈ powersetCard K univ with a ∈ A,
      (if Plain A a x (seen h S) then ∏ j, veilW p ρ h A a (seen h S j) else 0) ≤
        2*(1-(x:ℝ)/K)⁻¹ * ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, evenW p ρ A (seen h S j) := by
    by_cases hr : ∀ j, a ∈ seen h S j → (repeats (seen h S) a j).card ≤ 1
    · refine (le_of_eq (sum_congr rfl fun A _ => ?_)).trans
        (veil_compare ht (seen h S) (fun j => hS j (hc j).1) a hr)
      by_cases hxA : ∑ j, (seen h S j ∩ A).card ≤ x
      · rw [if_pos ⟨hxA,hr⟩,if_pos hxA]
      · rw [if_neg fun e => hxA e.1,if_neg hxA]
    · refine (le_of_eq (sum_eq_zero fun A _ => if_neg fun e => hr e.2)).trans ?_
      exact mul_nonneg (mul_nonneg (by norm_num) hω) hE
  have e2 : ∑ A ∈ powersetCard K univ with a ∈ A, veilFlat p ρ h A a S =
      (∑ A ∈ powersetCard K univ with a ∈ A,
        (if Plain A a x (seen h S) then ∏ j, veilW p ρ h A a (seen h S j) else 0)) * D +
      ∑ A ∈ powersetCard K univ with a ∈ A, veilFlat p ρ h A a S *
        if Plain A a x (seen h S) then 0 else 1 := by
    rw [sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun A _ => ?_
    unfold veilFlat
    rw [e1]
    split <;> ring
  rw [e2]
  refine add_le_add ?_ (le_of_eq (sum_congr rfl fun A _ => by congr))
  calc _ ≤ _ := mul_le_mul_of_nonneg_right h1 hD
    _ = _ := by simp only [e1]; rw [← sum_mul]; ring

/-- The averaged chance of electing the distinguished name. -/
theorem veil_tree (ht : Thin L K h T d x p ρ) (hclosed : Closed limit)
    (hd : ∀ R, limit R → ∀ j, (R j).card ≤ d) (hdL : d < L-K) (hNL : h+T*d < L)
    (hb : ((T*d:ℕ):ℝ)*(h/((L:ℝ)-(T*d:ℕ))) < 1) {z : ℝ} (hz : 1 ≤ z) (r : Rule T (L+o) limit) :
    ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, veilPick p ρ ht.law.le r A a ≤
      ((powersetCard K (univ : Finset (Fin L))).card : ℝ) *
        ((1-((T*d:ℕ):ℝ)*(h/((L:ℝ)-(T*d:ℕ))))⁻¹ *
          (2*(1-(x:ℝ)/K)⁻¹ + K*exception L K T d x p ρ z)) := by
  classical
  have hs := ht.law
  have hx := ht.group
  have hL : 0 < L := by have := hs.pos; have := hs.le; omega
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hω : 0 ≤ (1-(x:ℝ)/K)⁻¹ := by
    have : (x:ℝ)/K < 1 := by rw [div_lt_one hK]; exact_mod_cast (by omega : x < K)
    exact inv_nonneg.mpr (by linarith)
  have hκ2 : 0 ≤ (1-((T*d:ℕ):ℝ)*(h/((L:ℝ)-(T*d:ℕ))))⁻¹ := inv_nonneg.mpr (by linarith)
  set κ₂ := (1-((T*d:ℕ):ℝ)*(h/((L:ℝ)-(T*d:ℕ))))⁻¹
  set ω := 2*(1-(x:ℝ)/K)⁻¹
  have hω2 : 0 ≤ ω := mul_nonneg (by norm_num) hω
  set b := exception L K T d x p ρ z
  set P := (powersetCard K (univ : Finset (Fin L)))
  have lin (c : Fin (L+o)) (v : r.Seed → ℝ) (f : r.Seed → Fin (L+o) → ℝ) :
      (fun q : Fin (L+o) → ℝ => q c) (fun c => ∑ s, v s * f s c) =
        ∑ s, v s * (fun q : Fin (L+o) → ℝ => q c) (f s) := rfl
  have hq0 {q : Fin (L+o) → ℝ} (hq : Reading.lottery q) (c) : 0 ≤ q c := hq.1 c
  have hq1 {q : Fin (L+o) → ℝ} (hq : Reading.lottery q) (c) : q c ≤ 1 := by
    rw [← hq.2]; exact single_le_sum (fun c _ => hq.1 c) (mem_univ c)
  -- one seed
  have key (t : Tree T (L+o)) (hl : t.legal limit fun _ => ∅) :
      ∑ a, ∑ A ∈ P with a ∈ A, fold hs.le (fun S q =>
        (∏ j, chance (veilLaw p ρ h A a) (S j)) * q (poolName o a)) t (fun _ => ∅) ≤
          (P.card:ℝ) * (κ₂ * (ω + K*b)) := by
    have k1 (a : Fin L) (A) (hA : A ∈ P.filter fun A => a ∈ A) :
        fold hs.le (fun S q => (∏ j, chance (veilLaw p ρ h A a) (S j)) * q (poolName o a)) t
          (fun _ => ∅) ≤
        κ₂ * fold hs.le (fun S q => veilFlat p ρ h A a S * q (poolName o a)) t (fun _ => ∅) := by
      have haA := (mem_filter.mp hA).2
      rw [← fold_mul]
      refine fold_mono (limit:=limit) (fun R S q hS hR hq => ?_) t _ _ hl (within_empty _)
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hq0 hq _)
      refine weight_flat hs.le hNL hb (fun _ => veil_steady hs haA) ?_
      by_cases hc : ∀ j, Consistent (S j)
      · refine .inl ((sum_le_sum fun j _ => (within_card hS j (hc j)).trans (hd R hR j)).trans_eq ?_)
        simp
      · exact .inr hc
    have k2 (a : Fin L) : ∑ A ∈ P with a ∈ A,
        fold hs.le (fun S q => veilFlat p ρ h A a S * q (poolName o a)) t (fun _ => ∅) ≤
        ω * (∑ A ∈ P with a ∈ A, fold hs.le (fun S q =>
          flatWeight h (fun _ => evenW p ρ A) S * q (poolName o a)) t (fun _ => ∅)) +
        ∑ A ∈ P with a ∈ A, b := by
      have k3 : ∑ A ∈ P with a ∈ A, fold hs.le (fun S _ => veilFlat p ρ h A a S *
          if Plain A a x (seen h S) then 0 else 1) t (fun _ => ∅) ≤ ∑ A ∈ P with a ∈ A, b :=
        sum_le_sum fun A hA => exceptions hs hclosed hd hdL
          (mem_powersetCard.mp (mem_filter.mp hA).1).2 (mem_filter.mp hA).2 hz t hl
      refine le_trans ?_ (add_le_add_right k3 _)
      rw [← fold_sum,← fold_sum,← fold_sum,← fold_mul,← fold_add]
      refine fold_mono (limit:=limit) (fun R S q hS hR hq => ?_) t _ _ hl (within_empty _)
      have k4 := plain_leaf (S:=S) ht (fun j hc => (seen_within hS j hc).trans (hd R hR j)) a
      have k5 : 0 ≤ ∑ A ∈ P with a ∈ A, veilFlat p ρ h A a S *
          if Plain A a x (seen h S) then 0 else 1 := sum_nonneg fun A hA =>
        mul_nonneg (flatWeight_nonneg (fun _ => (veil_steady hs (mem_filter.mp hA).2).nonneg) S)
          (by split <;> norm_num)
      rw [← sum_mul,← sum_mul]
      refine (mul_le_mul_of_nonneg_right k4 (hq0 hq _)).trans ?_
      rw [add_mul,mul_assoc]
      refine add_le_add_right ?_ _
      refine (le_of_eq ?_).trans (mul_le_of_le_one_right k5 (hq1 hq (poolName o a)))
      congr 1
    have k6 : ∑ a, ∑ A ∈ P with a ∈ A, fold hs.le (fun S q =>
        flatWeight h (fun _ => evenW p ρ A) S * q (poolName o a)) t (fun _ => ∅) ≤ P.card := by
      rw [pair_sum fun A a => fold hs.le (fun S q =>
        flatWeight h (fun _ => evenW p ρ A) S * q (poolName o a)) t (fun _ => ∅)]
      have : ∑ _A ∈ P, (1:ℝ) = P.card := by simp
      rw [← this]
      refine sum_le_sum fun A _ => ?_
      rw [← fold_sum]
      refine (fold_super (limit:=limit) (U:=flatWeight h fun _ => evenW p ρ A) hL hclosed
        (fun R S q _ _ hq => ?_) (fun R S j i _ _ => flat_steady hs.le (fun _ => even_steady hs A) S j i)
        t _ _ hl (within_empty _)).trans_eq ?_
      · rw [← mul_sum]
        refine mul_le_of_le_one_right (flatWeight_nonneg (fun _ => (even_steady hs A).nonneg) S) ?_
        have h1 := hq.2
        rw [sum_names] at h1
        have h2 : ∑ a ∈ A, q (poolName o a) ≤ ∑ a, q (poolName o a) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hq.1 _
        have h3 : 0 ≤ ∑ t, q (outName L t) := sum_nonneg fun _ _ => hq.1 _
        linarith
      · rw [flatWeight_empty]
        exact prod_eq_one fun _ _ => even_empty _ _ _
    calc _ ≤ ∑ a, ∑ A ∈ P with a ∈ A, κ₂ * fold hs.le (fun S q =>
          veilFlat p ρ h A a S * q (poolName o a)) t (fun _ => ∅) :=
          sum_le_sum fun a _ => sum_le_sum fun A hA => k1 a A hA
      _ = κ₂ * ∑ a, ∑ A ∈ P with a ∈ A, fold hs.le (fun S q =>
          veilFlat p ρ h A a S * q (poolName o a)) t (fun _ => ∅) := by simp only [mul_sum]
      _ ≤ κ₂ * (ω * (P.card:ℝ) + (P.card:ℝ)*K*b) := by
          refine mul_le_mul_of_nonneg_left ((sum_le_sum fun a _ => k2 a).trans ?_) hκ2
          rw [sum_add_distrib,← mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left k6 hω2) (le_of_eq (pair_const b))
      _ = _ := by ring
  have h4 : ∑ a, ∑ A ∈ P with a ∈ A, veilPick p ρ hs.le r A a =
      ∑ s, r.weight s * ∑ a, ∑ A ∈ P with a ∈ A, fold hs.le (fun S q =>
        (∏ j, chance (veilLaw p ρ h A a) (S j)) * q (poolName o a)) (r.tree s) (fun _ => ∅) := by
    have e1 (a : Fin L) (A : Finset (Fin L)) : veilPick p ρ hs.le r A a = ∑ s, r.weight s *
        fold hs.le (fun S q => (∏ j, chance (veilLaw p ρ h A a) (S j)) * q (poolName o a))
          (r.tree s) (fun _ => ∅) :=
      random_fold hs.le r (veilLaw p ρ h A a) (fun q => q (poolName o a)) (lin _)
    simp only [e1,mul_sum]
    rw [sum_comm]
    simp only [fun a => sum_comm (s:=P.filter fun A => a ∈ A) (t:=(univ : Finset r.Seed))
      (f:=fun A s => r.weight s * fold hs.le (fun S q =>
        (∏ j, chance (veilLaw p ρ h A a) (S j)) * q (poolName o a)) (r.tree s) (fun _ => ∅))]
  rw [h4]
  calc _ ≤ ∑ s, r.weight s * ((P.card:ℝ) * (κ₂ * (ω + K*b))) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (key _ (r.legal s)) (r.nonneg s)
    _ = _ := by rw [← sum_mul,r.total,one_mul]

#print axioms JointRanks.Rare.veil_tree
end JointRanks.Rare
