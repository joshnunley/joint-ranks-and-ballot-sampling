import HideTotal

/-! The welfare bound for ballots that hide a name. The first version is for
elections that agree exactly on any d positions and holds for every number of draws.
The second allows a small excess on every draw. -/
noncomputable section
namespace JointRanks.Hide
open Finset Equiv JointRanks.Reading JointRanks.Rare
open JointRanks.Rankings (Voter later gain later_nonneg)
variable {r L o b m d T : ℕ} {k : Fin r → ℕ} {P α : ℕ → ℕ → ℝ} {A : Finset (Fin L)}
variable (R : Room r L o b k P α A) {x : Fin r → ℝ} {y η : ℝ}
include R

theorem own_group (a : Σ i, Fin (k i)) :
    1/(k a.1:ℝ)*(1/((a.1.val:ℝ)+1)) ≤ mean k (order b P α A (.inl a : Rival k A))
      (fun v => share b (bar b A (.inl a) v) v (own o (.inl a : Rival k A))) := by
  have h := mean_pick (ρ:=order b P α A (.inl a : Rival k A)) R.groups a.1 a.2
    fun _ => 1/((a.1.val:ℝ)+1)
  rw [← sum_mul,order_total R,one_mul] at h
  rw [← h]
  refine mean_mono (order_nonneg R _) fun v => ?_
  change _ ≤ share b (if v.1 a.1 = a.2 then a.1.val else r+b) v (.inl a)
  by_cases h : v.1 a.1 = a.2
  · rw [if_pos h,if_pos h,one_mul]
    unfold share size
    rw [if_pos (show a.1.val < r+b by have := a.1.isLt; omega)]
    change _ ≤ if (if v.1 a.1 = a.2 then a.1.val else r+b+1) ≤ a.1.val then _ else _
    rw [if_pos h,if_pos le_rfl]
    push_cast; exact le_rfl
  · rw [if_neg h,zero_mul]
    exact share_nonneg _ _ _

theorem own_hidden (a : {a // a ∈ A}) :
    solo r b (α 0 (b-1)) ≤ mean k (order b P α A (.inr a : Rival k A))
      (fun v => share b (bar b A (.inr a) v) v (own o (.inr a : Rival k A))) := by
  rw [← solo_sum R a,← mean_pool R.groups]
  refine mean_mono (order_nonneg R _) fun v => ?_
  change _ ≤ share b (if Alone b A a.1 v.2 then r+(v.2.symm a.1).val else r+b) v (.inr (.inl a.1))
  by_cases h : Alone b A a.1 v.2
  · obtain ⟨i,hi,hia⟩ := mem_lead.mp h.1
    have h1 : (v.2.symm a.1).val < b := by
      rw [show v.2.symm a.1 = i by rw [← hia,Equiv.symm_apply_apply]]; exact hi
    rw [if_pos h,if_pos h]
    unfold share size
    rw [if_pos (show r+(v.2.symm a.1).val < r+b by omega)]
    change _ ≤ if (if (v.2.symm a.1).val < b then r+(v.2.symm a.1).val else r+b+1) ≤
      r+(v.2.symm a.1).val then _ else _
    rw [if_pos h1,if_pos le_rfl]
    push_cast; exact le_rfl
  · rw [if_neg h]
    exact share_nonneg _ _ _

theorem own_total (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) :
    gain x + y*A.card*solo r b (α 0 (b-1)) ≤ ∑ θ : Rival k A, price x y θ *
      mean k (order b P α A θ) (fun v => share b (bar b A θ v) v (own o θ)) := by
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · rw [Fintype.sum_sigma]
    unfold gain
    refine sum_le_sum fun i _ => ?_
    have hki : (k i:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (R.groups i).ne'
    have h1 : ∑ _a : Fin (k i), x i*(1/(k i:ℝ)*(1/((i.val:ℝ)+1))) = x i/((i.val:ℝ)+1) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
    rw [← h1]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (own_group R ⟨i,a⟩) (hx i)
  · have h1 : ∑ _a : {a // a ∈ A}, y*solo r b (α 0 (b-1)) = y*A.card*solo r b (α 0 (b-1)) := by
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]; ring
    rw [← h1]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (own_hidden R a) hy

omit R in
/-- Upper bounds of the four kinds of columns. -/
structure Cap (r L o b : ℕ) (k : Fin r → ℕ) (A : Finset (Fin L)) (x : Fin r → ℝ)
    (y q β W : ℝ) : Prop where
  plain : total k A x y/((r+b+o:ℕ):ℝ) + y*A.card*(q*b/Aᶜ.card) ≤ W
  hidden : y*solo r b q + total k A x y*(b*β/((r+b+o:ℕ):ℝ)) ≤ W
  group : ∀ i, (later x i + y*A.card*solo r b q + total k A x y/((r+b+o:ℕ):ℝ))/k i ≤ W

theorem column_max (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) {β W : ℝ}
    (hβ : ∀ (θ : Rival k A), ∀ c ∈ A, weightOf b P α A θ {c} ≤ β)
    (hW : Cap r L o b k A x y (α 0 (b-1)) β W) (c : Cand k L o) :
    ∑ θ : Rival k A, price x y θ *
      mean k (order b P α A θ) (fun v => share b (bar b A θ v) v c) ≤ W := by
  have hb := R.block
  have hq : 0 ≤ α 0 (b-1) := R.flags.apos 0 (b-1) (by omega)
  have hs := solo_nonneg (r:=r) (b:=b) hq
  have hM : 0 ≤ total k A x y := add_nonneg
    (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx i)) (mul_nonneg (Nat.cast_nonneg _) hy)
  rcases c with c | (c | c)
  · refine (column_parts R hx hy (.inl c) (fun θ => long_group R θ c) (brief_group R hx c)
      (fun a => lone_group R a c)).trans (le_trans (le_of_eq ?_) (hW.group c.1))
    ring
  · by_cases hc : c ∈ A
    · rw [Fintype.sum_sum_type]
      have hB (θ : Rival k A) := long_hidden R θ c (hβ θ c hc)
      set B := (b:ℝ)*β*(1/((r+b+o:ℕ):ℝ)) with hBd
      have h1 : ∑ a : Σ i, Fin (k i), price x y (.inl a : Rival k A) *
          mean k (order b P α A (.inl a : Rival k A)) (fun v => share b (bar b A (.inl a) v) v
            (.inr (.inl c) : Cand k L o)) ≤ (∑ i, k i*x i)*B := by
        have h2 : ∑ a : Σ i, Fin (k i), x a.1 * B = (∑ i, k i*x i)*B := by
          rw [Fintype.sum_sigma,sum_mul]
          refine sum_congr rfl fun i _ => ?_
          change ∑ _a : Fin (k i), x i * B = _
          rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
        have h3 := brief_other (b:=b) (k:=k) (P:=P) (α:=α) (A:=A) (x:=x) (.inl c : Fin L ⊕ Fin o)
        rw [← h2]
        refine le_trans ?_ (add_le_of_nonpos_left h3)
        rw [← sum_add_distrib]
        refine sum_le_sum fun a _ => ?_
        change x a.1 * _ ≤ _
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (hx _)
        refine (mean_mono (order_nonneg R _) (share_group (A:=A) a · _)).trans ?_
        rw [mean_add]
        exact add_le_add_right (hB _) _
      have h2 : ∑ a : {a // a ∈ A}, price x y (.inr a : Rival k A) *
          mean k (order b P α A (.inr a : Rival k A)) (fun v => share b (bar b A (.inr a) v) v
            (.inr (.inl c) : Cand k L o)) ≤ y*solo r b (α 0 (b-1)) + A.card*(y*B) := by
        have h3 : ∑ a : {a // a ∈ A}, y*((if a.1 = c then solo r b (α 0 (b-1)) else 0)+B) =
            y*solo r b (α 0 (b-1)) + A.card*(y*B) := by
          simp only [mul_add,sum_add_distrib]
          rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_sum]
          congr 2
          rw [sum_eq_single (⟨c,hc⟩ : {a // a ∈ A})]
          · simp
          · intro a _ ha
            exact if_neg fun e => ha (Subtype.ext e)
          · simp
        rw [← h3]
        refine sum_le_sum fun a _ => ?_
        change y * _ ≤ _
        refine mul_le_mul_of_nonneg_left ?_ hy
        refine (mean_mono (order_nonneg R _) (share_hidden (k:=k) R.pool a · _)).trans ?_
        rw [mean_add]
        exact add_le_add (lone_hidden R a hc) (hB _)
      refine (add_le_add h1 h2).trans (le_trans (le_of_eq ?_) hW.hidden)
      rw [hBd]; unfold total; ring
    · refine (column_parts R hx hy (.inr (.inl c)) (fun θ => long_any R θ _) (brief_other _)
        (fun a => lone_filler R a (mem_compl.mpr hc))).trans (le_trans (le_of_eq ?_) hW.plain)
      ring
  · refine (column_parts R hx hy (.inr (.inr c)) (fun θ => long_any R θ _) (brief_other _)
      (fun a => lone_out a c)).trans (le_trans ?_ hW.plain)
    have : 0 ≤ y*A.card*(α 0 (b-1)*b/Aᶜ.card) := by positivity
    rw [mul_zero,add_zero,zero_add,mul_one_div]
    linarith

theorem single_flag (hbd : 1 ≤ b) {c : Fin L} (hc : c ∈ A) : flagW b P A {c} ≤ 1/A.card := by
  have h1 : ({c} : Finset (Fin L)) ∩ A = {c} := by simp [hc]
  have h2 : ({c} : Finset (Fin L)) ∩ Aᶜ = ∅ := by simp [hc]
  unfold flagW
  rw [h1,h2,card_singleton,card_empty,if_pos hbd]
  have h3 : P 1 0 ≤ 1 := by
    have h4 := R.flags.split 0 0 R.block
    have h5 := R.flags.zero 1 hbd
    rw [R.flags.one] at h4
    linarith
  have h6 : falling A.card 1 * falling Aᶜ.card 0 = A.card := by simp [falling]
  rw [h6]
  exact div_le_div_of_nonneg_right h3 (Nat.cast_nonneg _)

theorem weight_steady (θ : Rival k A) : Steady b (weightOf b P α A θ) where
  nonneg N := by
    rcases θ with a | a
    · exact flag_nonneg R.flags A N
    · exact favor_nonneg R.flags a.2 N
  step N hN := (weight_step R θ N hN).le

omit R in
theorem cost_of_factors (hm : 0 < m) {G V : ℝ} (hV : 0 < V)
    (h : ∀ F ∈ factors T m (perDraw d), G ≤ F*V) : G/V ≤ drawCost m T d := by
  refine le_csInf ⟨_,uniform_factor hm fun j => by simp⟩ fun F hF => ?_
  rw [div_le_iff₀ hV]
  exact h F hF

/-- Elections that agree on every d positions. The number of draws is arbitrary. -/
theorem hide_exact (e : Cand k L o ≃ Fin m) (hd : d < A.card) (hd1 : 1 ≤ d)
    (h1 : ∀ j k, j+k+1 ≤ d → A.card*α j k = P (j+1) k)
    (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) {W : ℝ} (hW0 : 0 < W)
    (hW : Cap r L o b k A x y (α 0 (b-1)) (1/A.card) W) (T : ℕ) :
    (gain x + y*A.card*solo r b (α 0 (b-1)))/W ≤ drawCost m T d := by
  classical
  have ho := R.out
  have hm : 0 < m := Fin.pos (e (.inr (.inr ⟨0,ho⟩)))
  have heq (θ : Rival k A) (N : Finset (Fin L)) (hN : N.card ≤ d) :
      weightOf b P α A θ N = flagW b P A N := by
    rcases θ with a | a
    · rfl
    · exact favor_eq a.2 hd h1 hN
  let ρ : Perm (Fin L) → ℝ := fillLaw b (flagW b P A)
  have hρ0 (G) : 0 ≤ ρ G := fillLaw_nonneg R.pool (flag_nonneg R.flags A) G
  have hρ1 : ∑ G, ρ G = 1 :=
    fill_total R.pool (fun N hN => flag_step R.flags R.hidden.le R.fillers hN) (flag_empty R.flags A)
  have hs1 : ∑ v, spread k ρ v = 1 := by
    have := mean_pool (ρ:=ρ) R.groups fun _ => 1
    simp only [mean,mul_one,hρ1] at this
    exact this
  refine cost_of_factors hm hW0 fun F hF => ?_
  refine (own_total R hx hy).trans ?_
  have h2 := hide_bound (T:=T) (d:=d) e R.groups R.pool ho (order_nonneg R) (order_total R)
    (hit_falls (d:=d) (spread_nonneg hρ0) hs1 (shown e b)) zero_le_one (fun θ E hE hc => ?_)
    hx hy (column_max R hx hy (fun θ c hc => ?_) hW) hF
  · rwa [one_pow,one_mul] at h2
  · unfold hit
    rw [hit_blend]
    refine blend_le e (fun E' hE' hc' => ?_) hE hc
    rw [one_mul]
    exact (fill_same R.pool (weight_step R θ)
      (fun N hN => flag_step R.flags R.hidden.le R.fillers hN) (heq θ) _ E' hE' hc' rfl).le
  · rw [heq θ _ (by rw [card_singleton]; exact hd1)]
    exact single_flag R R.block hc

omit R in
/-- A cost that obeys the lower bounds from complete rankings and from hidden names. Limited
draws and exact tables are two examples. -/
structure Hard (S : ℕ → ℕ → ℕ → ℝ) : Prop where
  full : ∀ C : ℝ, 0 < C → C < V 0 → ∀ᶠ m : ℕ in Filter.atTop, ∀ T d : ℕ, 2*√(C*m) ≤ S m T d
  hide : ∀ {r L o b m d : ℕ} {k : Fin r → ℕ} {P α : ℕ → ℕ → ℝ} {A : Finset (Fin L)}
    {x : Fin r → ℝ} {y W : ℝ} (_ : Room r L o b k P α A) (_ : Cand k L o ≃ Fin m), d < A.card →
    1 ≤ d → (∀ j k, j+k+1 ≤ d → A.card*α j k = P (j+1) k) → (∀ i, 0 ≤ x i) → 0 ≤ y → 0 < W →
    Cap r L o b k A x y (α 0 (b-1)) (1/A.card) W → ∀ T : ℕ,
      (gain x + y*A.card*solo r b (α 0 (b-1)))/W ≤ S m T d

omit R in
theorem draws_hard : Hard drawCost where
  full C h0 h1 := by
    filter_upwards [JointRanks.Rankings.full_lower h0 h1] with m h T d
    exact h T (perDraw d) fun _ => by simp
  hide R e hd hd1 h1 hx hy hW0 hW T := hide_exact R e hd hd1 h1 hx hy hW0 hW T

/-- Elections in which every reading of d positions has a small excess. -/
theorem hide_near (e : Cand k L o ≃ Fin m) (hd : d < A.card) (hd1 : 1 ≤ d) (hdb : d ≤ b)
    (hη : 0 ≤ η) (h1 : ∀ j k, j+k+1 ≤ d → A.card*α j k ≤ P (j+1) k)
    (h2 : ∀ j k, j+k+1 ≤ d →
      ((j:ℝ)+1)*(P (j+1) k - A.card*α j k) ≤ η*((A.card:ℝ)-d)*P (j+1) k)
    (hL : b+d < L) (hdL : (d:ℝ)*(b/((L:ℝ)-d)) < 1)
    (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) {W : ℝ} (hW0 : 0 < W)
    (hW : Cap r L o b k A x y (α 0 (b-1)) ((1+η)/A.card) W) (T : ℕ) :
    (gain x + y*A.card*solo r b (α 0 (b-1)))/
      (((1+η)*(1-(d:ℝ)*(b/((L:ℝ)-d)))⁻¹)^T*W) ≤ drawCost m T d := by
  classical
  have ho := R.out
  have hm : 0 < m := Fin.pos (e (.inr (.inr ⟨0,ho⟩)))
  set κ := (1-(d:ℝ)*(b/((L:ℝ)-d)))⁻¹
  have hκ : 0 < κ := inv_pos.mpr (by linarith)
  have hle (θ : Rival k A) (N : Finset (Fin L)) (hN : N.card ≤ d) :
      weightOf b P α A θ N ≤ (1+η)*flagW b P A N := by
    rcases θ with a | a
    · have := flag_nonneg R.flags A N
      change flagW b P A N ≤ _
      nlinarith
    · exact favor_le R.flags a.2 hd hη hdb h1 h2 hN
  have hS : Steady b (flagW b P A) := ⟨flag_nonneg R.flags A,fun N hN =>
    (flag_step R.flags R.hidden.le R.fillers hN).le⟩
  let Φ : Entries (Fin L) → ℝ := flatRow b (flagW b P A)
  have hΦ0 (E) : 0 ≤ Φ E := flatRow_nonneg (flag_nonneg R.flags A) E
  have hΦ (E i) : ∑ c, Φ (insert (i,c) E) ≤ Φ E := by
    have := flat_steady (T:=1) R.pool (fun _ => hS) (fun _ => E) 0 i
    simpa [flatWeight,grow] using this
  have hF₀ : Falls d (blend (k:=k) e b Φ) := {
    nonneg := blend_nonneg e hΦ0
    start := by
      rw [blend_empty e R.groups]
      exact (flatRow_empty _).trans_le (flag_empty R.flags A).le
    step := fun E p _ => blend_step e hΦ0 hΦ E p }
  refine cost_of_factors hm (by positivity) fun F hF => ?_
  refine (own_total R hx hy).trans ?_
  refine hide_bound (T:=T) (d:=d) e R.groups R.pool ho (order_nonneg R) (order_total R)
    hF₀ (by positivity) (fun θ E hE hc => ?_)
    hx hy (column_max R hx hy (fun θ c hc => ?_) hW) hF
  · refine blend_le e (fun E' hE' hc' => ?_) hE hc
    have h3 := weight_flat (T:=1) R.pool (N:=d) hL hdL (fun _ => weight_steady R θ)
      (S:=fun _ => E') (.inl (by simpa using hc'))
    simp only [flatWeight,univ_unique,prod_singleton] at h3
    refine h3.trans ?_
    have h4 : flatRow b (weightOf b P α A θ) E' ≤ (1+η)*Φ E' := by
      unfold Φ flatRow
      have hcut : (names (cut b E')).card ≤ d := by
        refine le_trans ?_ hc'
        exact card_image_le.trans (card_filter_le _ _)
      split
      · rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hle θ _ hcut) (falling_nonneg _ _)
      · simp
    calc _ ≤ κ*((1+η)*Φ E') := mul_le_mul_of_nonneg_left h4 hκ.le
      _ = _ := by ring
  · refine (hle θ _ (by rw [card_singleton]; exact hd1)).trans ?_
    calc _ ≤ (1+η)*(1/A.card) :=
          mul_le_mul_of_nonneg_left (single_flag R R.block hc) (by linarith)
      _ = _ := by ring

#print axioms JointRanks.Hide.hide_exact
#print axioms JointRanks.Hide.hide_near
end JointRanks.Hide
