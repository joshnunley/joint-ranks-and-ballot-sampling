import OneRead

/-! The intersection rule. One draw is the anchor. A name read on the anchor is
marked if it is also read on one of the probe draws. The rule chooses among the
first few marked names in the order of the anchor. The estimate below bounds the
chance of choosing a fixed candidate from below. It needs no independence
between different names. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {T m n : ℕ} {limit : Asked T m → Prop}

section pair
variable {Ω Ξ : Type} [Fintype Ω] [Fintype Ξ]

theorem sampled_pair (p : Ω → ℝ) (μ : Ξ → ℝ) (F : (Fin T → Ω) → (Fin T → Ξ) → ℝ) :
    sampled p (fun x => ∑ z : Fin T → Ξ, (∏ j, μ (z j)) * F x z) =
      sampled (fun e : Ω × Ξ => p e.1 * μ e.2) fun y => F (fun j => (y j).1) fun j => (y j).2 := by
  unfold sampled
  rw [← (Equiv.arrowProdEquivProdArrow (Fin T) (fun _ => Ω) (fun _ => Ξ)).symm.sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow,Equiv.coe_fn_symm_mk,prod_mul_distrib]
  ring

theorem anchor_prod {T : ℕ} {j : Fin T} {J : Finset (Fin T)} (hj : j ∉ J) (f g : Fin T → ℝ) :
    (∏ i, if i = j then f i else if i ∈ J then g i else 1) = f j * ∏ i ∈ J, g i := by
  classical
  have h (i : Fin T) : (if i = j then f i else if i ∈ J then g i else 1) =
      (if i = j then f i else 1) * if i ∈ J then g i else 1 := by
    by_cases hi : i = j
    · subst hi; simp [hj]
    · simp [hi]
  simp only [h,prod_mul_distrib]
  rw [prod_ite_eq' univ j f,if_pos (mem_univ j)]
  congr 1
  rw [prod_ite_mem,univ_inter]

/-- An anchor event together with independent probe events. -/
theorem sampled_anchor {p : Ω → ℝ} (hs : ∑ ω, p ω = 1) {j : Fin T} {J : Finset (Fin T)}
    (hj : j ∉ J) (f g : Ω → ℝ) :
    sampled p (fun x => f (x j) * ∏ i ∈ J, g (x i)) =
      (∑ ω, p ω * f ω) * (∑ ω, p ω * g ω)^J.card := by
  classical
  have h := sampled_prod (p:=p) (fun i ω => if i = j then f ω else if i ∈ J then g ω else 1)
  have hl (x : Fin T → Ω) := anchor_prod hj (fun i => f (x i)) (fun i => g (x i))
  simp only [hl] at h
  rw [h]
  have hr := anchor_prod hj (fun _ => ∑ ω, p ω * f ω) (fun _ => ∑ ω, p ω * g ω)
  rw [prod_const] at hr
  rw [← hr]
  refine prod_congr rfl fun i _ => ?_
  split
  · rfl
  split
  · rfl
  · simp [hs]

end pair

section rule
variable (j₀ : Fin T) (J : Finset (Fin T)) (L : ℕ)
variable (x : Fin T → Ballot m) (X : Asked T m)

def marked (c : Fin m) : Prop := (x j₀).symm c ∈ X j₀ ∧ ∃ j ∈ J, (x j).symm c ∈ X j

open Classical in
def early (c : Fin m) : Finset (Fin m) :=
  univ.filter fun c' => marked j₀ J x X c' ∧ (x j₀).symm c' < (x j₀).symm c

def chosen (c : Fin m) : Prop := marked j₀ J x X c ∧ (early j₀ J x X c).card < L

open Classical in
def share (c : Fin m) : ℝ := if chosen j₀ J L x X c then 1/L else 0

def meet (c : Fin m) : ℝ := share j₀ J L x X c + (1 - ∑ c', share j₀ J L x X c')/m

theorem share_nonneg (c : Fin m) : 0 ≤ share j₀ J L x X c := by
  unfold share; split <;> positivity

open Classical in
theorem share_total : ∑ c, share j₀ J L x X c ≤ 1 := by
  unfold share
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hc : (univ.filter fun c => chosen j₀ J L x X c).card ≤ (range L).card := by
    refine card_le_card_of_injOn (fun c => (early j₀ J x X c).card)
      (fun c hc => mem_coe.mpr (mem_range.mpr (mem_filter.mp (mem_coe.mp hc)).2.2)) ?_
    intro c hc d hd he
    have hc := (mem_filter.mp (mem_coe.mp hc)).2.1
    have hd := (mem_filter.mp (mem_coe.mp hd)).2.1
    have key {c d : Fin m} (hc : marked j₀ J x X c) (h : (x j₀).symm c < (x j₀).symm d) :
        (early j₀ J x X c).card < (early j₀ J x X d).card := by
      apply card_lt_card
      rw [ssubset_iff_of_subset]
      · exact ⟨c,by simp [early,hc,h],by simp [early]⟩
      · intro e
        simp only [early,mem_filter,mem_univ,true_and]
        exact fun ⟨h1,h2⟩ => ⟨h1,h2.trans h⟩
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne ((x j₀).symm.injective h)) with h | h
    · exact (key hc h).ne he
    · exact (key hd h).ne' he
  rw [card_range] at hc
  have hL' : (0:ℝ) < L := Nat.cast_pos.mpr hL
  rw [mul_one_div,div_le_one hL']
  exact_mod_cast hc

theorem meet_lottery (hm : 0 < m) : lottery (meet j₀ J L x X) := by
  have h := share_total j₀ J L x X
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun c => add_nonneg (share_nonneg _ _ _ _ _ c) (div_nonneg (by linarith) hm'.le),?_⟩
  unfold meet
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hm'.ne']
  ring

theorem position_reads {x y : Fin T → Ballot m} {X : Asked T m} {j : Fin T}
    (h : ∀ r ∈ X j, x j r = y j r) (c : Fin m) :
    ((x j).symm c ∈ X j ↔ (y j).symm c ∈ X j) ∧
      ((x j).symm c ∈ X j → (x j).symm c = (y j).symm c) := by
  have key {x y : Fin T → Ballot m} (h : ∀ r ∈ X j, x j r = y j r)
      (hc : (x j).symm c ∈ X j) : (x j).symm c = (y j).symm c := by
    rw [Equiv.eq_symm_apply,← h _ hc,Equiv.apply_symm_apply]
  exact ⟨⟨fun hc => key h hc ▸ hc,fun hc => key (fun r hr => (h r hr).symm) hc ▸ hc⟩,key h⟩

theorem meet_reads {x y : Fin T → Ballot m} (h₀ : ∀ r ∈ X j₀, x j₀ r = y j₀ r)
    (h : ∀ j ∈ J, ∀ r ∈ X j, x j r = y j r) : meet j₀ J L x X = meet j₀ J L y X := by
  have hm (c : Fin m) : marked j₀ J x X c ↔ marked j₀ J y X c :=
    and_congr (position_reads h₀ c).1 (exists_congr fun j =>
      and_congr_right fun hj => (position_reads (h j hj) c).1)
  have hs : share j₀ J L x X = share j₀ J L y X := by
    funext c
    suffices hi : chosen j₀ J L x X c ↔ chosen j₀ J L y X c by
      unfold share
      by_cases h : chosen j₀ J L x X c
      · rw [if_pos h,if_pos (hi.mp h)]
      · rw [if_neg h,if_neg fun h' => h (hi.mpr h')]
    unfold chosen
    by_cases hc : marked j₀ J x X c
    · have he : early j₀ J x X c = early j₀ J y X c := by
        ext d
        simp only [early,mem_filter,mem_univ,true_and,← hm d]
        refine and_congr_right fun hd => ?_
        rw [(position_reads h₀ c).2 hc.1,(position_reads h₀ d).2 hd.1]
      rw [he]
      exact and_congr_left fun _ => hm c
    · exact iff_of_false (fun h => hc h.1) fun h => hc ((hm c).mpr h.1)
  unfold meet
  rw [hs]

end rule

theorem one_sub_prod_le {J : Finset (Fin T)} (E : Fin T → Prop) [DecidablePred E] :
    (1 - ∏ j ∈ J, (1 - if E j then (1:ℝ) else 0)) = if ∃ j ∈ J, E j then 1 else 0 := by
  classical
  split
  · rename_i h
    obtain ⟨j,hj,he⟩ := h
    rw [prod_eq_zero hj (by simp [he]),sub_zero]
  · rename_i h
    push Not at h
    rw [prod_eq_one fun j hj => by simp [h j hj],sub_self]

section estimate
variable {Ξ : Type} [Fintype Ξ] (μ : Ξ → ℝ) (X : Ξ → Finset (Fin m))

open Classical in
def inclusion (r : Fin m) : ℝ := ∑ z, μ z * if r ∈ X z then 1 else 0
open Classical in
def pairing (r s : Fin m) : ℝ := ∑ z, μ z * if r ∈ X z ∧ s ∈ X z then 1 else 0

variable {μ X}

theorem intersection_rule (hm : 0 < m) (hμ : ∀ z, 0 ≤ μ z) (hs : ∑ z, μ z = 1)
    {j₀ : Fin T} {J : Finset (Fin T)} (hj : j₀ ∉ J) {L : ℕ} (hL : 0 < L)
    (hR : ∀ z : Fin T → Ξ, limit fun j => if j = j₀ ∨ j ∈ J then X (z j) else ∅) :
    ∃ r : Rule T m limit, r.Early ∧ ∀ n : ℕ, 0 < n → ∀ (P : Fin n → Ballot m) (u : Fin n → Fin m → ℝ),
      (∀ i, agrees (P i) (u i)) → ∀ a, ∀ s : Finset (Fin n), ∀ δ : ℝ,
        (∀ i ∈ s, ∑ c with (P i).symm c < (P i).symm a,
          pairing μ X ((P i).symm a) ((P i).symm c) * load P (inclusion μ X) c ≤ δ) →
        1/(L:ℝ) * ((∑ i ∈ s, inclusion μ X ((P i).symm a))/n *
            (1 - (1 - load P (inclusion μ X) a)^J.card) - J.card/(L:ℝ) * (s.card/(n:ℝ) * δ)) *
          welfare u a ≤ earned r P u := by
  classical
  have hL' : (0:ℝ) < L := Nat.cast_pos.mpr hL
  obtain ⟨r,he,hr⟩ := fixed_rule (T:=T) (m:=m) (limit:=limit) (I:=Fin T → Ξ)
    (fun z => ∏ j, μ (z j)) (fun z => prod_nonneg fun _ _ => hμ _)
    (by rw [← Fintype.prod_sum fun (_ : Fin T) z => μ z]; simp [hs])
    (fun z j => if j = j₀ ∨ j ∈ J then X (z j) else ∅) hR
    (fun z x => meet j₀ J L x fun j => X (z j))
    (fun z x => meet_lottery _ _ _ _ _ hm)
    (fun z x y h => meet_reads _ _ _ _
      (fun r hr => h j₀ r (by simpa using hr))
      (fun j hj r hr => h j r (by simpa [hj] using hr)))
  refine ⟨r,he,fun n hn P u hu a s δ hδ => ?_⟩
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hw := welfare_nonneg hu
  let p : Fin n × Ξ → ℝ := fun e => (1:ℝ)/n * μ e.2
  have hp : ∀ e, 0 ≤ p e := fun e => mul_nonneg (by positivity) (hμ _)
  have hp1 : ∑ e, p e = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [p,← mul_sum,hs,mul_one]
    exact uniform_total hn
  let hit (c : Fin m) (e : Fin n × Ξ) : ℝ := if (P e.1).symm c ∈ X e.2 then 1 else 0
  let A (e : Fin n × Ξ) : ℝ := (if e.1 ∈ s then 1 else 0) * hit a e
  let B (c : Fin m) (e : Fin n × Ξ) : ℝ :=
    A e * ((if (P e.1).symm c < (P e.1).symm a then 1 else 0) * hit c e)
  have hhit (c) : ∑ e, p e * hit c e = load P (inclusion μ X) c := by
    rw [Fintype.sum_prod_type]
    unfold load inclusion
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [p,hit,mul_assoc,← mul_sum]
    ring
  have hA : ∑ e, p e * A e = (∑ i ∈ s, inclusion μ X ((P i).symm a))/n := by
    rw [Fintype.sum_prod_type,← sum_filter_add_sum_filter_not univ (· ∈ s)]
    rw [sum_eq_zero (s:=univ.filter (· ∉ s)) fun i hi => by
      simp [A,(mem_filter.mp hi).2],add_zero,filter_mem_eq_inter,univ_inter,sum_div]
    refine sum_congr rfl fun i hi => ?_
    simp only [p,A,hit,hi,if_true,one_mul,inclusion,mul_assoc,← mul_sum]
    ring
  have hB : ∑ c, (∑ e, p e * B c e) * load P (inclusion μ X) c ≤ s.card/(n:ℝ) * δ := by
    have he (c) : (∑ e, p e * B c e) = (∑ i ∈ s, if (P i).symm c < (P i).symm a then
        pairing μ X ((P i).symm a) ((P i).symm c) else 0)/n := by
      rw [Fintype.sum_prod_type,← sum_filter_add_sum_filter_not univ (· ∈ s)]
      rw [sum_eq_zero (s:=univ.filter (· ∉ s)) fun i hi => by
        simp [B,A,(mem_filter.mp hi).2],add_zero,filter_mem_eq_inter,univ_inter,sum_div]
      refine sum_congr rfl fun i hi => ?_
      by_cases hc : (P i).symm c < (P i).symm a
      · simp only [p,B,A,hit,hi,hc,if_true,one_mul,pairing,mul_assoc,← mul_sum]
        rw [one_div,inv_mul_eq_div]
        congr 1
        refine sum_congr rfl fun z _ => ?_
        by_cases h1 : (P i).symm a ∈ X z <;> by_cases h2 : (P i).symm c ∈ X z <;> simp [h1,h2]
      · simp [B,hc]
    simp only [he,div_mul_eq_mul_div,← sum_div]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    simp only [sum_mul]
    rw [sum_comm,← nsmul_eq_mul]
    refine sum_le_card_nsmul s _ δ fun i hi => ?_
    refine le_trans (le_of_eq ?_) (hδ i hi)
    rw [sum_filter]
    exact sum_congr rfl fun c _ => by split <;> simp
  let R (y : Fin T → Fin n × Ξ) : ℝ := (A (y j₀) - A (y j₀) * ∏ j ∈ J, (1 - hit a (y j))) +
    (-(1/(L:ℝ))) * ∑ c, ∑ j ∈ J, B c (y j₀) * hit c (y j)
  have hmean : sampled p R = (∑ i ∈ s, inclusion μ X ((P i).symm a))/n *
      (1 - (1 - load P (inclusion μ X) a)^J.card) -
      J.card/(L:ℝ) * ∑ c, (∑ e, p e * B c e) * load P (inclusion μ X) c := by
    have h1 : sampled p (fun y => A (y j₀)) = (∑ i ∈ s, inclusion μ X ((P i).symm a))/n := by
      rw [sampled_one_draw hp1,hA]
    have h2 : sampled p (fun y => A (y j₀) * ∏ j ∈ J, (1 - hit a (y j))) =
        (∑ i ∈ s, inclusion μ X ((P i).symm a))/n * (1 - load P (inclusion μ X) a)^J.card := by
      rw [sampled_anchor hp1 hj A fun e => 1 - hit a e,hA]
      simp only [mul_sub,mul_one,sum_sub_distrib,hp1,hhit]
    have h3 : sampled p (fun y => ∑ c, ∑ j ∈ J, B c (y j₀) * hit c (y j)) =
        J.card * ∑ c, (∑ e, p e * B c e) * load P (inclusion μ X) c := by
      rw [sampled_sum univ fun c y => ∑ j ∈ J, B c (y j₀) * hit c (y j),mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [sampled_sum J fun j y => B c (y j₀) * hit c (y j),← nsmul_eq_mul]
      refine sum_eq_card_nsmul fun j hj' => ?_
      rw [sampled_two_draws hp1 (fun h : j₀ = j => hj (by rw [h]; exact hj')) (B c) (hit c),hhit]
    have h4 : sampled p (fun y => A (y j₀) - A (y j₀) * ∏ j ∈ J, (1 - hit a (y j))) =
        (∑ i ∈ s, inclusion μ X ((P i).symm a))/n *
          (1 - (1 - load P (inclusion μ X) a)^J.card) := by
      have := sampled_add (p:=p) (fun y => A (y j₀))
        (fun y => (-1) * (A (y j₀) * ∏ j ∈ J, (1 - hit a (y j))))
      rw [sampled_mul,h1,h2] at this
      rw [mul_sub,mul_one]
      convert this using 1
      · congr 1; funext y; ring
      · ring
    unfold R
    rw [sampled_add,h4,sampled_mul,h3]
    ring
  have hpoint (y : Fin T → Fin n × Ξ) :
      1/(L:ℝ) * welfare u a * R y ≤
        ∑ c, meet j₀ J L (fun j => P (y j).1) (fun j => X (y j).2) c * welfare u c := by
    let x : Fin T → Ballot m := fun j => P (y j).1
    let Y : Asked T m := fun j => X (y j).2
    have hR' : R y ≤ if chosen j₀ J L x Y a then 1 else 0 := by
      have hh (c : Fin m) : hit c (y j₀) = if (x j₀).symm c ∈ Y j₀ then 1 else 0 := rfl
      have h0 (c : Fin m) (e) : 0 ≤ hit c e := by unfold hit; split <;> norm_num
      have hA0 (e) : 0 ≤ A e := mul_nonneg (by split <;> norm_num) (h0 _ _)
      have hA1 (e) : A e ≤ 1 := by unfold A hit; split <;> split <;> norm_num
      have hB0 (c e) : 0 ≤ B c e :=
        mul_nonneg (hA0 e) (mul_nonneg (by split <;> norm_num) (h0 _ _))
      have hpr : 1 - ∏ j ∈ J, (1 - hit a (y j)) =
          if ∃ j ∈ J, (x j).symm a ∈ Y j then 1 else 0 :=
        one_sub_prod_le (J:=J) fun j => (x j).symm a ∈ Y j
      have hR1 : R y = A (y j₀) * (if ∃ j ∈ J, (x j).symm a ∈ Y j then 1 else 0) -
          1/(L:ℝ) * ∑ c, ∑ j ∈ J, B c (y j₀) * hit c (y j) := by
        rw [← hpr]; unfold R; ring
      have hS : 0 ≤ 1/(L:ℝ) * ∑ c, ∑ j ∈ J, B c (y j₀) * hit c (y j) :=
        mul_nonneg (by positivity) (sum_nonneg fun c _ => sum_nonneg fun j _ =>
          mul_nonneg (hB0 _ _) (h0 _ _))
      rw [hR1]
      by_cases hs' : (y j₀).1 ∈ s ∧ (x j₀).symm a ∈ Y j₀ ∧ ∃ j ∈ J, (x j).symm a ∈ Y j
      · obtain ⟨hs1,hs2,hs3⟩ := hs'
        have hA2 : A (y j₀) = 1 := by
          change (if (y j₀).1 ∈ s then (1:ℝ) else 0) * (if (x j₀).symm a ∈ Y j₀ then 1 else 0) = 1
          rw [if_pos hs1,if_pos hs2,one_mul]
        rw [hA2,if_pos hs3,mul_one]
        by_cases hc : (early j₀ J x Y a).card < L
        · rw [if_pos ⟨⟨hs2,hs3⟩,hc⟩]; linarith
        · rw [if_neg fun h => hc h.2]
          push Not at hc
          have hcount : ((early j₀ J x Y a).card : ℝ) ≤
              ∑ c, ∑ j ∈ J, B c (y j₀) * hit c (y j) := by
            rw [← nsmul_one,← sum_const]
            refine le_trans (sum_le_sum fun c hc => ?_)
              (sum_le_sum_of_subset_of_nonneg (subset_univ (early j₀ J x Y a)) fun c _ _ =>
                sum_nonneg fun j _ => mul_nonneg (hB0 _ _) (h0 _ _))
            obtain ⟨⟨hc1,j,hj1,hj2⟩,hc2⟩ := (mem_filter.mp hc).2
            have hb : B c (y j₀) = 1 := by
              change A (y j₀) * ((if (x j₀).symm c < (x j₀).symm a then (1:ℝ) else 0) *
                (if (x j₀).symm c ∈ Y j₀ then 1 else 0)) = 1
              rw [hA2,if_pos hc2,if_pos hc1]; norm_num
            have hj3 : hit c (y j) = 1 := if_pos hj2
            refine le_trans ?_ (single_le_sum (f:=fun j => B c (y j₀) * hit c (y j))
              (fun j _ => mul_nonneg (hB0 _ _) (h0 _ _)) hj1)
            simp [hb,hj3]
          have : (1:ℝ) ≤ 1/(L:ℝ) * ∑ c, ∑ j ∈ J, B c (y j₀) * hit c (y j) := by
            rw [one_div,inv_mul_eq_div,le_div_iff₀ hL',one_mul]
            exact le_trans (by exact_mod_cast hc) hcount
          linarith
      · have hz : A (y j₀) * (if ∃ j ∈ J, (x j).symm a ∈ Y j then (1:ℝ) else 0) = 0 := by
          change ((if (y j₀).1 ∈ s then (1:ℝ) else 0) * (if (x j₀).symm a ∈ Y j₀ then 1 else 0)) *
            (if ∃ j ∈ J, (x j).symm a ∈ Y j then (1:ℝ) else 0) = 0
          by_cases h1 : (y j₀).1 ∈ s <;> by_cases h2 : (x j₀).symm a ∈ Y j₀ <;>
            by_cases h3 : ∃ j ∈ J, (x j).symm a ∈ Y j <;> simp [h1,h2,h3]
          exact hs' ⟨h1,h2,h3⟩
        rw [hz]
        have : (0:ℝ) ≤ if chosen j₀ J L x Y a then 1 else 0 := by split <;> norm_num
        linarith
    have hsh : 1/(L:ℝ) * R y ≤ share j₀ J L x Y a := by
      refine (mul_le_mul_of_nonneg_left hR' (by positivity)).trans_eq ?_
      unfold share; split <;> simp
    have hle : share j₀ J L x Y a ≤ meet j₀ J L x Y a := by
      have := share_total j₀ J L x Y
      have : 0 ≤ (1 - ∑ c', share j₀ J L x Y c')/m := div_nonneg (by linarith) (Nat.cast_nonneg _)
      unfold meet; linarith
    calc 1/(L:ℝ) * welfare u a * R y = 1/(L:ℝ) * R y * welfare u a := by ring
      _ ≤ meet j₀ J L x Y a * welfare u a := mul_le_mul_of_nonneg_right (hsh.trans hle) (hw a)
      _ ≤ _ := single_le_sum (f:=fun c => meet j₀ J L x Y c * welfare u c)
        (fun c _ => mul_nonneg ((meet_lottery _ _ _ _ _ hm).1 c) (hw c)) (mem_univ a)
  have hearn : earned r P u = sampled p fun y =>
      ∑ c, meet j₀ J L (fun j => P (y j).1) (fun j => X (y j).2) c * welfare u c := by
    unfold earned
    rw [← sampled_pair (fun _ : Fin n => (1:ℝ)/n) μ fun x z =>
      ∑ c, meet j₀ J L (fun j => P (x j)) (fun j => X (z j)) c * welfare u c]
    congr 1
    funext x
    simp only [hr,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun c _ => by
      rw [mul_assoc]; rfl
  rw [hearn]
  refine le_trans ?_ (sampled_mono hp hpoint)
  rw [sampled_mul,hmean]
  have hc : (0:ℝ) ≤ J.card/(L:ℝ) := by positivity
  have := mul_le_mul_of_nonneg_left hB hc
  calc _ = 1/(L:ℝ) * welfare u a * ((∑ i ∈ s, inclusion μ X ((P i).symm a))/n *
          (1 - (1 - load P (inclusion μ X) a)^J.card) - J.card/(L:ℝ) * (s.card/(n:ℝ) * δ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by positivity) (hw a))

end estimate

#print axioms JointRanks.Reading.intersection_rule
end JointRanks.Reading
