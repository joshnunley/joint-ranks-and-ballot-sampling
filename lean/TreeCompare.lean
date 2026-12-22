import TreeRef

/-! Every adaptive procedure satisfies the averaged bounds of `rare_lower`, up to
the chance of a history in which a companion of the distinguished name repeats. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p : ℝ}

/-- Names seen on each draw among the first h places. -/
def seen (h : ℕ) (S : History T L) (j : Fin T) : Finset (Fin L) := names (cut h (S j))

def trueWeight (p : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (S : History T L) : ℝ :=
  ∏ j, chance (rowLaw p h A a) (S j)

theorem chance_nonneg {ρ : Perm (Fin L) → ℝ} (h0 : ∀ G, 0 ≤ ρ G) (E : Entries (Fin L)) :
    0 ≤ chance ρ E := sum_nonneg fun G _ => mul_nonneg (h0 G) (by split <;> norm_num)

theorem chance_inconsistent (ρ : Perm (Fin L) → ℝ) {E : Entries (Fin L)} (hE : ¬ Consistent E) :
    chance ρ E = 0 :=
  sum_eq_zero fun G _ => by rw [if_neg fun h => hE (matches_consistent h),mul_zero]

theorem card_split (h : ℕ) (E : Entries (Fin L)) : (cut h E).card + (deep h E).card = E.card :=
  card_filter_add_card_filter_not (s:=E) (fun e => e.1.val < h)

theorem within_card {hh : h ≤ L} {S : History T L} {R : Asked T (L+o)} (hS : Within hh S R)
    (j : Fin T) (hc : Consistent (S j)) : (S j).card ≤ (R j).card := by
  refine card_le_card_of_injOn (fun e => spots hh (.inl e.1)) (fun e he => hS j e he) ?_
  intro e he f hf hef
  exact hc.1 he hf (Sum.inl_injective ((spots hh).injective hef))

/-- The comparison at one history. -/
theorem leaf_compare (hs : Sizes L K h p) {N u : ℕ} (hNK : N < K) (hNL : h+N < L)
    (hb : (N:ℝ)*(h/((L:ℝ)-N)) < 1)
    (hbal : p*K ≤ h*(1-p)*(1-(u:ℝ)*N/K)) {S : History T L}
    (hS : ∑ j, (S j).card ≤ N ∨ ¬ ∀ j, Consistent (S j))
    (hu : (∀ j, (seen h S j).card ≤ u) ∨ ¬ ∀ j, Consistent (S j))
    (a : Fin L) (hf : Fresh (seen h S) a) :
    ∑ A ∈ powersetCard K univ with a ∈ A, trueWeight p h A a S ≤
      ((1-(N:ℝ)/K)⁻¹*(1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹) *
        ∑ A ∈ powersetCard K univ with a ∈ A, refWeight p K h A S := by
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hκ1 : 0 ≤ (1-(N:ℝ)/K)⁻¹ := by
    have : (N:ℝ)/K < 1 := (div_lt_one hK).mpr (by exact_mod_cast hNK)
    exact inv_nonneg.mpr (by linarith)
  have hκ2 : 0 ≤ (1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹ := inv_nonneg.mpr (by linarith)
  by_cases hc : ∀ j, Consistent (S j)
  swap
  · push Not at hc
    obtain ⟨j,hj⟩ := hc
    rw [sum_eq_zero fun A _ => prod_eq_zero (mem_univ j) (chance_inconsistent _ hj)]
    exact mul_nonneg (mul_nonneg hκ1 hκ2)
      (sum_nonneg fun A _ => refWeight_nonneg hs.p0 hs.p1 A S)
  have hS := hS.resolve_right (not_not.mpr hc)
  have hu := hu.resolve_right (not_not.mpr hc)
  let s (j : Fin T) : ℕ := (deep h (S j)).card
  have hcut (j) : Consistent (cut h (S j)) := (hc j).subset (filter_subset _ _)
  have hcs (j) : (seen h S j).card ≤ (S j).card := by
    unfold seen
    rw [(hcut j).names_card]
    exact card_filter_le _ _
  have hds : ∑ j, s j ≤ N := (sum_le_sum fun j _ => card_filter_le _ _).trans hS
  have h1 : ∑ A ∈ powersetCard K univ with a ∈ A, trueWeight p h A a S ≤
      (∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, seenRow p h K A a (seen h S j)) *
        ∏ j, 1/falling (L-h) (s j) := by
    rw [sum_mul]
    refine sum_le_sum fun A hA => ?_
    obtain ⟨hA,ha⟩ := mem_filter.mp hA
    unfold trueWeight
    rw [← prod_mul_distrib]
    refine prod_le_prod (fun j _ => chance_nonneg (rowLaw_nonneg hs.p0 hs.p1 _ _ _) _) fun j _ => ?_
    refine (row_bound hs.p0 hs.p1 hs.pos hs.le (mem_powersetCard.mp hA).2 ha (S j)).trans ?_
    rw [mul_one_div]
    exact le_rfl
  have h2 := rare_compare (R:=N) (u:=u) hs.p0 hs.p1 (Nat.cast_pos.mpr hs.pos) hNK hbal
    (seen h S) hu ((sum_le_sum fun j _ => hcs j).trans hS) a hf
  have h3 := falling_rows hNL hb s hds
  have h4 : ∑ A ∈ powersetCard K univ with a ∈ A, refWeight p K h A S =
      (∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, plainRow p K A (seen h S j)) *
        ∏ j, 1/falling L (s j) := by
    rw [sum_mul]
    refine sum_congr rfl fun A _ => ?_
    unfold refWeight
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    unfold refRow
    rw [if_pos ⟨hcut j,(hc j).subset (filter_subset _ _)⟩,mul_one_div]
    rfl
  have hpl : 0 ≤ ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, plainRow p K A (seen h S j) :=
    sum_nonneg fun A _ => prod_nonneg fun j _ => plainRow_nonneg hs.p0 hs.p1 _ _
  rw [h4]
  calc _ ≤ _ := h1
    _ ≤ ((1-(N:ℝ)/K)⁻¹ * ∑ A ∈ powersetCard K univ with a ∈ A,
          ∏ j, plainRow p K A (seen h S j)) *
        ((1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹ * ∏ j, 1/falling L (s j)) :=
      mul_le_mul h2 h3 (prod_nonneg fun j _ => div_nonneg zero_le_one (falling_nonneg _ _))
        (mul_nonneg hκ1 hpl)
    _ = _ := by ring

open Classical in
/-- Weight of the histories in which a companion repeats. -/
def spoiled (p : ℝ) (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (S : History T L) : ℝ :=
  trueWeight p h A a S * if Fresh (seen h S) a then 0 else 1

theorem trueWeight_nonneg (hs : Sizes L K h p) (A : Finset (Fin L)) (a : Fin L)
    (S : History T L) : 0 ≤ trueWeight p h A a S :=
  prod_nonneg fun _ _ => chance_nonneg (rowLaw_nonneg hs.p0 hs.p1 _ _ _) _

theorem fold_bound (hs : Sizes L K h p) {N u : ℕ} (hNK : N < K) (hNL : h+N < L)
    (hb : (N:ℝ)*(h/((L:ℝ)-N)) < 1) (hbal : p*K ≤ h*(1-p)*(1-(u:ℝ)*N/K))
    {limit : Asked T (L+o) → Prop} (hN : ∀ R, limit R → ∑ j, (R j).card ≤ N)
    (hu : ∀ R (S : History T L), Within hs.le S R → limit R → (∀ j, Consistent (S j)) →
      ∀ j, (seen h S j).card ≤ u)
    (t : Tree T (L+o)) (ht : t.legal limit fun _ => ∅)
    (φ : Fin L → (Fin (L+o) → ℝ) → ℝ) (h0 : ∀ a q, Reading.lottery q → 0 ≤ φ a q)
    (h1 : ∀ a q, Reading.lottery q → φ a q ≤ 1) :
    ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A,
        fold hs.le (fun S q => trueWeight p h A a S * φ a q) t (fun _ => ∅) ≤
      ((1-(N:ℝ)/K)⁻¹*(1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹) *
        (∑ a, ∑ A ∈ powersetCard K univ with a ∈ A,
          fold hs.le (fun S q => refWeight p K h A S * φ a q) t (fun _ => ∅)) +
      ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A,
        fold hs.le (fun S _ => spoiled p h A a S) t (fun _ => ∅) := by
  classical
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← fold_sum,← fold_sum,← fold_sum,← fold_mul,← fold_add]
  refine fold_mono (limit:=limit) (fun R S q hS hR hq => ?_) t _ _ ht (within_empty _)
  have hsp : 0 ≤ ∑ A ∈ powersetCard K univ with a ∈ A, spoiled p h A a S :=
    sum_nonneg fun A _ => mul_nonneg (trueWeight_nonneg hs A a S) (by split <;> norm_num)
  rw [← sum_mul,← sum_mul,← mul_assoc]
  by_cases hf : Fresh (seen h S) a
  · refine (mul_le_mul_of_nonneg_right ?_ (h0 a q hq)).trans (le_add_of_nonneg_right hsp)
    refine leaf_compare hs hNK hNL hb hbal ?_ ?_ a hf
    · by_cases hc : ∀ j, Consistent (S j)
      · exact .inl ((sum_le_sum fun j _ => within_card hS j (hc j)).trans (hN R hR))
      · exact .inr hc
    · by_cases hc : ∀ j, Consistent (S j)
      · exact .inl (hu R S hS hR hc)
      · exact .inr hc
  · have h2 : ∑ A ∈ powersetCard K univ with a ∈ A, spoiled p h A a S =
        ∑ A ∈ powersetCard K univ with a ∈ A, trueWeight p h A a S :=
      sum_congr rfl fun A _ => by unfold spoiled; rw [if_neg hf,mul_one]
    rw [h2]
    have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hκ1 : 0 ≤ (1-(N:ℝ)/K)⁻¹ := by
      have : (N:ℝ)/K < 1 := (div_lt_one hK).mpr (by exact_mod_cast hNK)
      exact inv_nonneg.mpr (by linarith)
    have hκ2 : 0 ≤ (1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹ := inv_nonneg.mpr (by linarith)
    have h3 : 0 ≤ ∑ A ∈ powersetCard K univ with a ∈ A, refWeight p K h A S :=
      sum_nonneg fun A _ => refWeight_nonneg hs.p0 hs.p1 A S
    have h4 : 0 ≤ ∑ A ∈ powersetCard K univ with a ∈ A, trueWeight p h A a S :=
      sum_nonneg fun A _ => trueWeight_nonneg hs A a S
    have h5 := mul_le_of_le_one_right h4 (h1 a q hq)
    have h6 := mul_nonneg (mul_nonneg (mul_nonneg hκ1 hκ2) h3) (h0 a q hq)
    linarith

/-- Averages for a random rule. -/
theorem selects_fold (hh : h ≤ L) {limit : Asked T (L+o) → Prop} (r : Rule T (L+o) limit)
    (A : Finset (Fin L)) (a : Fin L) (g : (Fin (L+o) → ℝ) → ℝ)
    (hg : ∀ v : r.Seed → ℝ, ∀ f : r.Seed → Fin (L+o) → ℝ,
      g (fun c => ∑ s, v s * f s c) = ∑ s, v s * g (f s)) :
    sampled (rowLaw p h A a) (fun x => g (r.output fun j => ballot hh (x j))) =
      ∑ s, r.weight s * fold hh (fun S q => trueWeight p h A a S * g q) (r.tree s) (fun _ => ∅) := by
  have h1 (x : Fin T → Perm (Fin L)) : g (r.output fun j => ballot hh (x j)) =
      ∑ s, r.weight s * g ((r.tree s).run fun j => ballot hh (x j)) :=
    hg r.weight fun s => (r.tree s).run fun j => ballot hh (x j)
  simp only [h1]
  rw [sampled_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sampled_mul]
  congr 1
  unfold trueWeight
  rw [← process]
  refine congrArg _ (funext fun x => ?_)
  have : fits (fun _ => ∅ : History T L) x = 1 := by
    unfold fits
    exact prod_eq_one fun j _ => if_pos fun e he => absurd he (notMem_empty e)
  rw [this,one_mul]

theorem tree_hyp (hs : Sizes L K h p) {N u : ℕ} (hNK : N < K) (hNL : h+N < L)
    (hb : (N:ℝ)*(h/((L:ℝ)-N)) < 1) (hbal : p*K ≤ h*(1-p)*(1-(u:ℝ)*N/K))
    {limit : Asked T (L+o) → Prop} (hclosed : Closed limit)
    (hN : ∀ R, limit R → ∑ j, (R j).card ≤ N)
    (hu : ∀ R (S : History T L), Within hs.le S R → limit R → (∀ j, Consistent (S j)) →
      ∀ j, (seen h S j).card ≤ u) {b : ℝ} (hb0 : 0 ≤ b)
    (hsp : ∀ t : Tree T (L+o), t.legal limit (fun _ => ∅) → ∀ A : Finset (Fin L), A.card = K →
      ∀ a ∈ A, fold hs.le (fun S _ => spoiled p h A a S) t (fun _ => ∅) ≤ b)
    (r : Rule T (L+o) limit) : ∃ X : ℝ, 0 ≤ X ∧ X ≤ 1 ∧
      ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, selects p hs.le r A a ≤
        ((powersetCard K (univ : Finset (Fin L))).card : ℝ) *
          (((1-(N:ℝ)/K)⁻¹*(1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹)*X+K*b) ∧
      ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, leaves p hs.le r A a ≤
        ((powersetCard K (univ : Finset (Fin L))).card : ℝ) * K *
          (((1-(N:ℝ)/K)⁻¹*(1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹)*(1-X)+K*b) := by
  classical
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hκ1 : 0 ≤ (1-(N:ℝ)/K)⁻¹ := by
    have : (N:ℝ)/K < 1 := (div_lt_one (by linarith)).mpr (by exact_mod_cast hNK)
    exact inv_nonneg.mpr (by linarith)
  have hκ2 : 0 ≤ (1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹ := inv_nonneg.mpr (by linarith)
  set κ := (1-(N:ℝ)/K)⁻¹*(1-(N:ℝ)*(h/((L:ℝ)-N)))⁻¹
  have hκ : 0 ≤ κ := mul_nonneg hκ1 hκ2
  set D : ℝ := ((powersetCard K (univ : Finset (Fin L))).card : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (card_pos.mpr
    (powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)))
  let qB (q : Fin (L+o) → ℝ) : ℝ := ∑ d, q (poolName o d)
  let qO (q : Fin (L+o) → ℝ) : ℝ := ∑ t, q (outName L t)
  have hBO (q) (hq : Reading.lottery q) : qB q + qO q = 1 := by
    have := hq.2
    rwa [sum_names] at this
  have hB0 (q) (hq : Reading.lottery q) : 0 ≤ qB q := sum_nonneg fun _ _ => hq.1 _
  have hO0 (q) (hq : Reading.lottery q) : 0 ≤ qO q := sum_nonneg fun _ _ => hq.1 _
  let V (A : Finset (Fin L)) (s : r.Seed) (g : (Fin (L+o) → ℝ) → ℝ) : ℝ :=
    fold hs.le (fun S q => refWeight p K h A S * g q) (r.tree s) (fun _ => ∅)
  have hV0 (A s g) (hg : ∀ q, Reading.lottery q → 0 ≤ g q) : 0 ≤ V A s g :=
    fold_nonneg (limit:=limit) (fun R S q _ _ hq =>
      mul_nonneg (refWeight_nonneg hs.p0 hs.p1 A S) (hg q hq)) _ _ _ (r.legal s) (within_empty _)
  have hV1 (A) (hA : A ∈ powersetCard K (univ : Finset (Fin L))) (s) : V A s qB + V A s qO ≤ 1 := by
    unfold V
    rw [← fold_add]
    refine (fold_super (U:=refWeight p K h A) (by omega) hclosed (fun R S q _ _ hq => ?_)
      (fun R S j i _ _ => refWeight_step hs.p0 hs.p1 (mem_powersetCard.mp hA).2 S j i)
      _ _ _ (r.legal s) (within_empty _)).trans_eq (refWeight_empty hs.p1 hs.p0 A)
    rw [← mul_add,hBO q hq,mul_one]
  let S (A : Finset (Fin L)) (g) : ℝ := ∑ s, r.weight s * V A s g
  have hS0 (A g) (hg : ∀ q, Reading.lottery q → 0 ≤ g q) : 0 ≤ S A g :=
    sum_nonneg fun s _ => mul_nonneg (r.nonneg s) (hV0 A s g hg)
  have hS1 (A) (hA : A ∈ powersetCard K (univ : Finset (Fin L))) : S A qB + S A qO ≤ 1 := by
    unfold S
    rw [← sum_add_distrib,← r.total]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_add]
    exact mul_le_of_le_one_right (r.nonneg s) (hV1 A hA s)
  let X : ℝ := (∑ A ∈ powersetCard K univ, S A qB)/D
  have hX : ∑ A ∈ powersetCard K univ, S A qB = D*X := by unfold X; field_simp
  have hXO : ∑ A ∈ powersetCard K univ, S A qO ≤ D*(1-X) := by
    have : ∑ A ∈ powersetCard K univ, (S A qB + S A qO) ≤
        ∑ _A ∈ powersetCard K (univ : Finset (Fin L)), (1:ℝ) := sum_le_sum hS1
    rw [sum_add_distrib,hX,sum_const,nsmul_eq_mul,mul_one] at this
    linarith
  -- one bound for both choices
  have key (φ : Fin L → (Fin (L+o) → ℝ) → ℝ) (h0 : ∀ a q, Reading.lottery q → 0 ≤ φ a q)
      (h1 : ∀ a q, Reading.lottery q → φ a q ≤ 1) :
      ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, ∑ s, r.weight s *
          fold hs.le (fun S q => trueWeight p h A a S * φ a q) (r.tree s) (fun _ => ∅) ≤
        κ * (∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, S A (φ a)) + D*K*b := by
    have e1 (f : Finset (Fin L) → Fin L → r.Seed → ℝ) :
        ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, ∑ s, r.weight s * f A a s =
          ∑ s, r.weight s * ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, f A a s := by
      simp only [mul_sum]
      rw [sum_comm]
      simp only [fun a => sum_comm (s:=(powersetCard K univ).filter fun A => a ∈ A)
        (t:=(univ : Finset r.Seed)) (f:=fun A s => r.weight s * f A a s)]
    rw [e1]
    change _ ≤ κ * (∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, ∑ s, r.weight s * V A s (φ a)) + _
    rw [e1 fun A a s => V A s (φ a),mul_sum]
    have e2 : ∑ s, r.weight s * (D*K*b) = D*K*b := by rw [← sum_mul,r.total,one_mul]
    rw [← e2,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have h2 := fold_bound hs hNK hNL hb hbal hN hu (r.tree s) (r.legal s) φ h0 h1
    have h3 : ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A,
        fold hs.le (fun S _ => spoiled p h A a S) (r.tree s) (fun _ => ∅) ≤ D*K*b := by
      refine (sum_le_sum fun a _ => sum_le_sum fun A hA => ?_).trans_eq (pair_const b)
      obtain ⟨hA,ha⟩ := mem_filter.mp hA
      exact hsp _ (r.legal s) A (mem_powersetCard.mp hA).2 a ha
    calc _ ≤ r.weight s * _ := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right h3 _))
          (r.nonneg s)
      _ = _ := by ring
  have lin (c : Fin (L+o)) (v : r.Seed → ℝ) (f : r.Seed → Fin (L+o) → ℝ) :
      (fun q : Fin (L+o) → ℝ => q c) (fun c => ∑ s, v s * f s c) =
        ∑ s, v s * (fun q : Fin (L+o) → ℝ => q c) (f s) := rfl
  refine ⟨X,div_nonneg (sum_nonneg fun A _ => hS0 A qB hB0) hD.le,?_,?_,?_⟩
  · have := (sum_nonneg fun A _ => hS0 A qO hO0).trans hXO
    nlinarith
  · have h1 := key (fun a q => q (poolName o a)) (fun a q hq => hq.1 _) (fun a q hq => by
      have := single_le_sum (fun c _ => hq.1 c) (mem_univ (poolName o a))
      rwa [hq.2] at this)
    have h2 : ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, S A (fun q => q (poolName o a)) ≤ D*X := by
      rw [pair_sum fun A a => S A (fun q => q (poolName o a)),← hX]
      refine sum_le_sum fun A _ => ?_
      unfold S
      rw [sum_comm]
      refine sum_le_sum fun s _ => ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (r.nonneg s)
      unfold V
      rw [← fold_sum]
      refine fold_mono (limit:=limit) (fun R S q _ _ hq => ?_) _ _ _ (r.legal s) (within_empty _)
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun _ _ _ => hq.1 _) (refWeight_nonneg hs.p0 hs.p1 A S)
    have h3 := mul_le_mul_of_nonneg_left h2 hκ
    have h4 : ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, selects p hs.le r A a =
        ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, ∑ s, r.weight s *
          fold hs.le (fun S q => trueWeight p h A a S * q (poolName o a)) (r.tree s) (fun _ => ∅) :=
      sum_congr rfl fun a _ => sum_congr rfl fun A _ =>
        selects_fold hs.le r A a (fun q => q (poolName o a)) (lin _)
    rw [h4]
    refine h1.trans ?_
    linarith
  · have h1 := key (fun _ q => qO q) (fun _ q hq => hO0 q hq)
      (fun _ q hq => by linarith [hBO q hq,hB0 q hq])
    have h2 : ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A, S A qO ≤ D*K*(1-X) := by
      rw [pair_sum fun A _ => S A qO]
      have : ∀ A ∈ powersetCard K (univ : Finset (Fin L)), ∑ _a ∈ A, S A qO = K * S A qO := by
        intro A hA
        rw [sum_const,(mem_powersetCard.mp hA).2,nsmul_eq_mul]
      rw [sum_congr rfl this,← mul_sum]
      calc _ ≤ (K:ℝ)*(D*(1-X)) := mul_le_mul_of_nonneg_left hXO (by linarith)
        _ = _ := by ring
    have h3 := mul_le_mul_of_nonneg_left h2 hκ
    have h4 : D*K*b ≤ D*K*(K*b) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb0 hK)
      (mul_nonneg hD.le (by linarith))
    have h5 : ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, leaves p hs.le r A a =
        ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, ∑ s, r.weight s *
          fold hs.le (fun S q => trueWeight p h A a S * qO q) (r.tree s) (fun _ => ∅) :=
      sum_congr rfl fun a _ => sum_congr rfl fun A _ =>
        selects_fold hs.le r A a qO fun v f => by
          unfold qO
          simp only [mul_sum]
          exact sum_comm
    rw [h5]
    refine h1.trans ?_
    linarith

#print axioms JointRanks.Rare.tree_hyp
end JointRanks.Rare
