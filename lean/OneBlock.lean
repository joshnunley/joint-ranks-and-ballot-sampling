import Blocks

/-! One block of ranks read through random windows. A draw supplies u of the k
positions in the block. Matches between an anchor draw and t probe draws cover
the block at the cost stated in the paper. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {T m : ℕ} {limit : Asked T m → Prop}

/-- Fraction of ballots on which the name lies in the block. -/
def presence {n : ℕ} (P : Fin n → Ballot m) (I : Finset (Fin m)) (c : Fin m) : ℝ :=
  load P (fun r => if r ∈ I then 1 else 0) c

open Classical in
/-- Total presence of the names earlier in the same block. -/
def ahead {n : ℕ} (P : Fin n → Ballot m) (I : Finset (Fin m)) (a : Fin m) (i : Fin n) : ℝ :=
  ∑ c with (P i).symm c < (P i).symm a, if (P i).symm c ∈ I then presence P I c else 0

theorem presence_bounds {n : ℕ} (hn : 0 < n) (P : Fin n → Ballot m) (I : Finset (Fin m))
    (c : Fin m) : 0 ≤ presence P I c ∧ presence P I c ≤ 1 := by
  refine ⟨load_nonneg P (fun r => by split <;> norm_num) c,?_⟩
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  unfold presence load
  rw [div_le_one hn']
  refine (sum_le_card_nsmul univ _ (1:ℝ) fun i _ => ?_).trans_eq (by simp)
  dsimp only
  split <;> norm_num

/-- Limits that allow a window of u positions in the block on the anchor and probes. -/
def allows (limit : Asked T m → Prop) (I : Finset (Fin m)) (u : ℕ) (j₀ : Fin T)
    (J : Finset (Fin T)) : Prop :=
  ∀ S : Asked T m, (∀ j, S j ⊆ I ∧ (S j).card = u) →
    limit fun j => if j = j₀ ∨ j ∈ J then S j else ∅

theorem window_select (hm : 0 < m) {I : Finset (Fin m)} {u : ℕ} (h0 : 0 < u) (hu : u ≤ I.card)
    {j₀ : Fin T} {J : Finset (Fin T)} (hj : j₀ ∉ J) (hR : allows limit I u j₀ J)
    {L : ℕ} (hL : 0 < L) :
    ∃ r : Rule T m limit, r.Early ∧ ∀ n : ℕ, 0 < n → ∀ (P : Fin n → Ballot m) (v : Fin n → Fin m → ℝ),
      (∀ i, agrees (P i) (v i)) → ∀ a, ∀ s : Finset (Fin n), (∀ i ∈ s, (P i).symm a ∈ I) →
        ∀ D : ℝ, (∀ i ∈ s, ahead P I a i ≤ D) →
        1/(L:ℝ) * ((u:ℝ)/I.card * (s.card/n) * (1 - (1 - (u:ℝ)/I.card * presence P I a)^J.card) -
          J.card/(L:ℝ) * (s.card/(n:ℝ) * (((u:ℝ)/I.card)^3 * D))) * welfare v a ≤
            earned r P v := by
  classical
  have hw (z) : 0 ≤ windowWeight I u z := by unfold windowWeight; positivity
  obtain ⟨r,he,hr⟩ := intersection_rule (T:=T) (limit:=limit) hm (μ:=windowWeight I u)
    (X:=Subtype.val) hw (window_total hu) hj hL
    (fun z => hR (fun j => (z j).1) fun j => mem_powersetCard.mp (z j).2)
  refine ⟨r,he,fun n hn P v hv a s hs D hD => ?_⟩
  have hload (c) : load P (inclusion (windowWeight I u) Subtype.val) c =
      (u:ℝ)/I.card * presence P I c := by
    unfold presence load
    rw [mul_div_assoc',mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [window_inclusion h0 hu]
    by_cases hi : (P i).symm c ∈ I <;> simp [hi]
  have h := hr n hn P v hv a s (((u:ℝ)/I.card)^3 * D) (fun i hi => by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD i hi) (by positivity))
    unfold ahead
    rw [mul_sum]
    refine sum_le_sum fun c hc => ?_
    rw [hload]
    have hne : (P i).symm a ≠ (P i).symm c := (mem_filter.mp hc).2.ne'
    have hp := window_pairing h0 hu hne
    have hq := (presence_bounds hn P I c).1
    refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_
    simp only [hs i hi,true_and]
    split
    · ring
    · simp)
  rw [hload] at h
  convert h using 4
  rw [sum_congr rfl fun i hi => (window_inclusion h0 hu _).trans (if_pos (hs i hi)),
    sum_const,nsmul_eq_mul]
  ring

theorem hit_chance {y : ℝ} {t : ℕ} (h0 : 0 ≤ y) (h1 : y ≤ 1) (h : t*y ≤ 1) :
    t*y/2 ≤ 1 - (1-y)^t := by
  have h2 : 1 + t*y ≤ (1+y)^t := one_add_mul_le_pow (by linarith) t
  have h3 : (1-y)^t * (1+y)^t ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have h4 : 0 ≤ (1-y)^t := pow_nonneg (by linarith) t
  have h5 : 0 ≤ t*y := by positivity
  have h6 : (1-y)^t * (1+t*y) ≤ 1 := (mul_le_mul_of_nonneg_left h2 h4).trans h3
  nlinarith

theorem hit_mono {x y : ℝ} {t : ℕ} (h : y ≤ x) (hx : x ≤ 1) :
    1 - (1-y)^t ≤ 1 - (1-x)^t := by
  have := pow_le_pow_left₀ (by linarith : 0 ≤ 1-x) (by linarith : 1-x ≤ 1-y) t
  linarith

theorem one_block (hm : 0 < m) (h00 : limit fun _ => ∅) {I : Finset (Fin m)} {k u : ℕ}
    (hI : ∀ r ∈ I, k ≤ r.val) (hk : I.card = k) (h0 : 0 < u) (hu : u ≤ k)
    {j₀ : Fin T} (h1 : ∀ r : Fin m, limit fun i => if i = j₀ then {r} else ∅)
    {J : Finset (Fin T)} (hj : j₀ ∉ J) (hJ : 0 < J.card) (hR : allows limit I u j₀ J)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hcap : δ * J.card * u ≤ √m) :
    Covered T m limit (2*δ*√m + 20*m/(δ^4*J.card*u^2)) I := by
  classical
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hss : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
  have hk0 : 0 < k := h0.trans_le hu
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk0
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr h0
  have huk : (u:ℝ) ≤ k := by exact_mod_cast hu
  have ht : (0:ℝ) < J.card := Nat.cast_pos.mpr hJ
  let L := ⌈4/δ^2⌉₊
  have hL1 : 4/δ^2 ≤ (L:ℝ) := Nat.le_ceil _
  have hL0 : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hL1
  have hL2 : (L:ℝ) ≤ 5/δ^2 := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 4/δ^2 by positivity)).le
    refine this.trans ?_
    have : 1 ≤ 1/δ^2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc 4/δ^2+1 ≤ 4/δ^2+1/δ^2 := by linarith
      _ = _ := by ring
  have hIn : I.Nonempty := card_pos.mp (hk ▸ hk0)
  let v : Fin m → ℝ := fun r => if r ∈ I then 1/(k:ℝ) else 0
  have hv : lottery v := by
    refine ⟨fun r => by unfold v; split <;> positivity,?_⟩
    unfold v
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hk,nsmul_eq_mul]
    field_simp
  obtain ⟨r1,he1,hr1⟩ := single_rule j₀ h1 v hv
  obtain ⟨r2,he2,hr2⟩ := uniform_rule (T:=T) (limit:=limit) hm h00
  obtain ⟨r3,he3,hr3⟩ := window_select (T:=T) (limit:=limit) hm h0 (hk ▸ hu) hj hR (L:=L)
    (Nat.cast_pos.mp hL0)
  refine ⟨Fin 3,inferInstance,![δ*√m,δ*√m,20*m/(δ^4*J.card*u^2)],![r1,r2,r3],
    fun z => by fin_cases z; exacts [he1,he2,he3],?_,?_,?_⟩
  · intro z; fin_cases z <;> simp <;> positivity
  · simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val]
    linarith
  intro n hn P w hw a
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    hr2 n hn P w hw]
  let D : ℝ := k/(δ*√m)
  let H : Finset (Fin n) := univ.filter fun i => (P i).symm a ∈ I ∧ D ≤ ahead P I a i
  let G : Finset (Fin n) := univ.filter fun i => (P i).symm a ∈ I ∧ ¬ D ≤ ahead P I a i
  have hpart : part P w I a = (∑ i ∈ H, w i a)/n + (∑ i ∈ G, w i a)/n := by
    unfold part H G
    rw [← add_div,← sum_filter,← filter_filter,← filter_filter,sum_filter_add_sum_filter_not]
  have hheavy : (∑ i ∈ H, w i a)/n ≤ δ*√m * earned r1 P w := by
    have h := heavy_cover hw hv.1 a (1/(δ*√m)) H fun i hi => by
      have hi := (mem_filter.mp hi).2.2
      have hv' (c) : load P v c = presence P I c / k := by
        unfold presence load v
        rw [div_div,mul_comm (n:ℝ),← div_div]
        congr 1
        rw [sum_div]
        refine sum_congr rfl fun i _ => ?_
        dsimp only
        split
        · rfl
        · rw [zero_div]
      calc 1/(δ*√m) = D/k := by unfold D; field_simp
        _ ≤ ahead P I a i / k := div_le_div_of_nonneg_right hi hk'.le
        _ ≤ _ := by
          unfold ahead
          rw [sum_div]
          refine sum_le_sum fun c _ => ?_
          rw [hv']
          refine div_le_div_of_nonneg_right ?_ hk'.le
          split
          · exact le_rfl
          · exact (presence_bounds hn P I c).1
    rw [← hr1 n hn P w,one_div,inv_mul_le_iff₀ (by positivity)] at h
    exact h
  have he3 : 0 ≤ earned r3 P w := earned_nonneg r3 hw
  let f : ℝ := G.card/n
  have hf0 : 0 ≤ f := by positivity
  have hlight : (∑ i ∈ G, w i a)/n ≤ f/k := by
    unfold f
    rw [div_div,mul_comm (n:ℝ),← div_div]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    refine (sum_le_card_nsmul G _ (1/(k:ℝ)) fun i hi => ?_).trans_eq (by rw [nsmul_eq_mul]; ring)
    refine (utility_le (hw i) a).trans (one_div_le_one_div_of_le hk' ?_)
    have : (k:ℝ) ≤ ((P i).symm a).val := by exact_mod_cast hI _ (mem_filter.mp hi).2.1
    linarith
  rw [hpart]
  suffices hG : (∑ i ∈ G, w i a)/n ≤ δ*√m*(1/m) + 20*m/(δ^4*J.card*u^2) * earned r3 P w by
    linarith
  by_cases hf : f < δ*k/√m
  · have h3 : 0 ≤ 20*m/(δ^4*J.card*u^2) * earned r3 P w := mul_nonneg (by positivity) he3
    have h4 : f/k ≤ δ*√m*(1/m) := by
      rw [div_le_iff₀ hk']
      refine hf.le.trans_eq ?_
      rw [div_eq_iff hs.ne']
      field_simp
      nlinarith
    linarith
  push Not at hf
  have hGa : (∑ i ∈ G, w i a)/n ≤ welfare w a :=
    div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun i _ _ => (hw i).1 a) hn'.le
  have hfa : f ≤ presence P I a := by
    unfold f presence load
    refine div_le_div_of_nonneg_right ?_ hn'.le
    rw [sum_boole]
    exact_mod_cast card_le_card fun i hi => by
      simp only [mem_filter,mem_univ,true_and]; exact (mem_filter.mp hi).2.1
  have h := hr3 n hn P w hw a G (fun i hi => (mem_filter.mp hi).2.1) D
    (fun i hi => (not_le.mp (mem_filter.mp hi).2.2).le)
  rw [hk] at h
  let y : ℝ := δ*u/√m
  have hy0 : 0 < y := by positivity
  have hty : J.card*y ≤ 1 := by
    unfold y; rw [mul_div_assoc',div_le_one hs]; linarith
  have hg : y ≤ (u:ℝ)/k * f := by
    calc y = (u:ℝ)/k * (δ*k/√m) := by unfold y; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hf (by positivity)
  have hx1 : (u:ℝ)/k * presence P I a ≤ 1 :=
    mul_le_one₀ ((div_le_one hk').mpr huk) (presence_bounds hn P I a).1 (presence_bounds hn P I a).2
  have hx : y ≤ (u:ℝ)/k * presence P I a :=
    hg.trans (mul_le_mul_of_nonneg_left hfa (by positivity))
  have hhit := (hit_chance hy0.le (hx.trans hx1) hty).trans (hit_mono (t:=J.card) hx hx1)
  have hbad : J.card/(L:ℝ) * (((u:ℝ)/k)^2 * D) ≤ J.card*y/4 := by
    have h1 : ((u:ℝ)/k)^2 * D ≤ u/(δ*√m) := by
      have : ((u:ℝ)/k)^2 * D = u/(δ*√m) * (u/k) := by unfold D; field_simp
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hk').mpr huk)
    have h2 : J.card/(L:ℝ) ≤ J.card*δ^2/4 := by
      rw [div_le_iff₀ hL0]
      have := mul_le_mul_of_nonneg_left hL1 (show 0 ≤ J.card*δ^2/4 by positivity)
      calc (J.card:ℝ) = J.card*δ^2/4*(4/δ^2) := by field_simp
        _ ≤ _ := this
    calc _ ≤ J.card*δ^2/4 * (u/(δ*√m)) := mul_le_mul h2 h1 (by unfold D; positivity) (by positivity)
      _ = _ := by unfold y; field_simp
  have hcoef : δ^4*J.card*u^2/(20*m) ≤ 1/(L:ℝ) * ((u:ℝ)/k * f *
      (1 - (1 - (u:ℝ)/k * presence P I a)^J.card) -
        J.card/(L:ℝ) * (f * (((u:ℝ)/k)^3 * D))) := by
    have e1 : (u:ℝ)/k * f * (1 - (1 - (u:ℝ)/k * presence P I a)^J.card) -
        J.card/(L:ℝ) * (f * (((u:ℝ)/k)^3 * D)) = ((u:ℝ)/k * f) *
          ((1 - (1 - (u:ℝ)/k * presence P I a)^J.card) - J.card/(L:ℝ) * (((u:ℝ)/k)^2 * D)) := by ring
    rw [e1]
    have e2 : y * (J.card*y/4) ≤ ((u:ℝ)/k * f) *
        ((1 - (1 - (u:ℝ)/k * presence P I a)^J.card) - J.card/(L:ℝ) * (((u:ℝ)/k)^2 * D)) :=
      mul_le_mul hg (by linarith) (by positivity) (by positivity)
    have e3 : δ^2/5 ≤ 1/(L:ℝ) := by
      rw [le_div_iff₀ hL0]
      calc δ^2/5*L ≤ δ^2/5*(5/δ^2) := mul_le_mul_of_nonneg_left hL2 (by positivity)
        _ = 1 := by field_simp
    calc δ^4*J.card*u^2/(20*m) = δ^2/5 * (y * (J.card*y/4)) := by
          have e4 : √(m:ℝ)^2 = m := sq_sqrt hm'.le
          unfold y; field_simp; rw [e4]; ring
      _ ≤ _ := mul_le_mul e3 e2 (by positivity) (by positivity)
  have hM : 0 < 20*m/(δ^4*J.card*u^2) := by positivity
  have hfin : welfare w a ≤ 20*m/(δ^4*J.card*u^2) * earned r3 P w := by
    have h5 := (mul_le_mul_of_nonneg_right hcoef (welfare_nonneg hw a)).trans h
    calc welfare w a = 20*m/(δ^4*J.card*u^2) * (δ^4*J.card*u^2/(20*m) * welfare w a) := by
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h5 hM.le
  have : 0 ≤ δ*√m*(1/m) := by positivity
  linarith

#print axioms JointRanks.Reading.window_select
#print axioms JointRanks.Reading.one_block
end JointRanks.Reading
