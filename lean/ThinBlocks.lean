import SampleUpper

/-! One random block. At great depth a rule first picks a block of ranks at
random and then looks for a match inside it. The performance is averaged over
the blocks before the comparison with the rival. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {T m : ℕ} {limit : Asked T m → Prop}

theorem thin_identity {A E t u m w : ℝ} (hA : A ≠ 0) (hE : E ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0)
    (hm : m ≠ 0) :
    w = 4*A^2*m^2/(t*u^2*E^2)/A*(u*(A*(E/(A*m)))*(t*u*(E/(A*m))/4)*w) := by
  field_simp

theorem thin_factor {u k r X t D : ℝ} (hk : k ≠ 0) :
    u*r*(X-t*((u/k)^2*D)) = u/k*(k*r)*X - t*(k*r*((u/k)^3*D)) := by
  field_simp

theorem thin_blocks (hm : 0 < m) (h00 : limit fun _ => ∅) {B : Type} [Fintype B] [Nonempty B]
    {I : B → Finset (Fin m)} {k : B → ℕ} (hI : ∀ β, ∀ r ∈ I β, k β ≤ r.val)
    (hk : ∀ β, (I β).card = k β) (hdis : ∀ β γ, β ≠ γ → Disjoint (I β) (I γ)) {u : ℕ} (h0 : 0 < u)
    (hu : ∀ β, u ≤ k β) {j₀ : Fin T} (h1 : ∀ r : Fin m, limit fun i => if i = j₀ then {r} else ∅)
    {J : Finset (Fin T)} (hj : j₀ ∉ J) (hJ : 0 < J.card) (hR : ∀ β, allows limit (I β) u j₀ J)
    {A E : ℝ} (hA : (Fintype.card B : ℝ) ≤ A) (hE : 0 < E) (hcap : J.card * u * E ≤ A*m)
    (hdeep : ∀ β, 4*A^2*u*m ≤ k β*E^2) {U : Finset (Fin m)} (hU : ∀ r ∈ U, ∃ β, r ∈ I β) :
    Covered T m limit (3*E + 4*A^2*m^2/(J.card*u^2*E^2)) U := by
  classical
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr h0
  have ht : (0:ℝ) < J.card := Nat.cast_pos.mpr hJ
  have hb : (0:ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  have hA' : 0 < A := hb.trans_le hA
  have hk0 (β) : 0 < k β := h0.trans_le (hu β)
  have hk' (β) : (0:ℝ) < k β := Nat.cast_pos.mpr (hk0 β)
  have huk (β) : (u:ℝ) ≤ k β := by exact_mod_cast hu β
  set b : ℝ := (Fintype.card B : ℝ)
  let v (β : B) : Fin m → ℝ := fun r => if r ∈ I β then 1/(k β:ℝ) else 0
  have hv (β) : lottery (v β) := by
    refine ⟨fun r => by unfold v; split <;> positivity,?_⟩
    unfold v
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hk,nsmul_eq_mul]
    have := hk' β
    field_simp
  choose r1 he1 hr1 using fun β => single_rule (limit:=limit) j₀ h1 (v β) (hv β)
  obtain ⟨r2,he2,hr2⟩ := uniform_rule (T:=T) (limit:=limit) hm h00
  choose r3 he3 hr3 using fun β => window_select (T:=T) (limit:=limit) hm h0
    (show u ≤ (I β).card by rw [hk]; exact hu β) hj (hR β) (L:=1) one_pos
  set W : ℝ := 4*A^2*m^2/(J.card*u^2*E^2)
  have hW : 0 < W := by positivity
  refine ⟨B ⊕ B ⊕ Unit,inferInstance,Sum.elim (fun _ => E/b) (Sum.elim (fun _ => W/b) fun _ => 2*E),
    Sum.elim r1 (Sum.elim r3 fun _ => r2),
    by rintro (β|β|_); exacts [he1 β,he3 β,he2],?_,?_,?_⟩
  · rintro (_|_|_) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> positivity
  · simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,nsmul_eq_mul,
      Fintype.card_unit,Nat.cast_one,one_mul]
    have e1 : (Fintype.card B:ℝ)*(E/b) = E := mul_div_cancel₀ _ hb.ne'
    have e2 : (Fintype.card B:ℝ)*(W/b) = W := mul_div_cancel₀ _ hb.ne'
    rw [e1,e2]; linarith
  intro n hn P w hw a
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,hr2 n hn P w hw]
  let D (β : B) : ℝ := b*k β/E
  let Hv (β : B) : Finset (Fin n) := univ.filter fun i => (P i).symm a ∈ I β ∧ D β ≤ ahead P (I β) a i
  let G (β : B) : Finset (Fin n) := univ.filter fun i => (P i).symm a ∈ I β ∧ ¬ D β ≤ ahead P (I β) a i
  have hpart (β) : part P w (I β) a = (∑ i ∈ Hv β, w i a)/n + (∑ i ∈ G β, w i a)/n := by
    unfold part Hv G
    rw [← add_div,← sum_filter,← filter_filter,← filter_filter,sum_filter_add_sum_filter_not]
  have hheavy (β) : (∑ i ∈ Hv β, w i a)/n ≤ E/b * earned (r1 β) P w := by
    have h := heavy_cover hw (hv β).1 a (b/E) (Hv β) fun i hi => by
      have hi := (mem_filter.mp hi).2.2
      have hv' (c) : load P (v β) c = presence P (I β) c / k β := by
        unfold presence load v
        rw [div_div,mul_comm (n:ℝ),← div_div]
        congr 1
        rw [sum_div]
        refine sum_congr rfl fun i _ => ?_
        dsimp only
        split
        · rfl
        · rw [zero_div]
      have := hk' β
      calc b/E = D β/k β := by unfold D; field_simp
        _ ≤ ahead P (I β) a i / k β := div_le_div_of_nonneg_right hi (hk' β).le
        _ ≤ _ := by
          unfold ahead
          rw [sum_div]
          refine sum_le_sum fun c _ => ?_
          rw [hv']
          refine div_le_div_of_nonneg_right ?_ (hk' β).le
          split
          · exact le_rfl
          · exact (presence_bounds hn P (I β) c).1
    rw [← hr1 β n hn P w] at h
    calc _ = E/b*(b/E*((∑ i ∈ Hv β, w i a)/n)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have he3 (β) : 0 ≤ earned (r3 β) P w := earned_nonneg (r3 β) hw
  let f (β : B) : ℝ := (G β).card/n
  let ρ (β : B) : ℝ := f β/k β
  have hf0 (β) : 0 ≤ f β := by positivity
  have hρ0 (β) : 0 ≤ ρ β := div_nonneg (hf0 β) (hk' β).le
  have hlight (β) : (∑ i ∈ G β, w i a)/n ≤ ρ β := by
    unfold ρ f
    rw [div_div,mul_comm (n:ℝ),← div_div]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    refine (sum_le_card_nsmul (G β) _ (1/(k β:ℝ)) fun i hi => ?_).trans_eq
      (by rw [nsmul_eq_mul]; ring)
    refine (utility_le (hw i) a).trans (one_div_le_one_div_of_le (hk' β) ?_)
    have : (k β:ℝ) ≤ ((P i).symm a).val := by exact_mod_cast hI β _ (mem_filter.mp hi).2.1
    linarith
  have hsplit : part P w U a ≤ ∑ β, part P w (I β) a := by
    unfold part
    rw [← sum_div,sum_comm]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hn'.le
    have h0 : ∀ β ∈ (univ : Finset B), 0 ≤ if (P i).symm a ∈ I β then w i a else 0 := fun β _ => by
      split; exacts [(hw i).1 a,le_rfl]
    by_cases hi : (P i).symm a ∈ U
    · obtain ⟨β,hr⟩ := hU _ hi
      have h := single_le_sum h0 (mem_univ β)
      rw [if_pos hr] at h
      rw [if_pos hi]
      exact h
    · rw [if_neg hi]; exact sum_nonneg h0
  have hsum1 : ∑ β, (∑ i ∈ Hv β, w i a)/n ≤ ∑ β, E/b * earned (r1 β) P w :=
    sum_le_sum fun β _ => hheavy β
  suffices hG : ∑ β, (∑ i ∈ G β, w i a)/n ≤
      ∑ β, W/b * earned (r3 β) P w + 2*E*(1/m) by
    calc _ ≤ _ := hsplit
      _ = ∑ β, (∑ i ∈ Hv β, w i a)/n + ∑ β, (∑ i ∈ G β, w i a)/n := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun β _ => hpart β
      _ ≤ _ := by linarith
  -- blocks that matter
  let ρ₀ : ℝ := E/(A*m)
  have hρ₀ : 0 < ρ₀ := by positivity
  let K : Finset B := univ.filter fun β => ρ₀ ≤ ρ β
  have hsmall : ∑ β ∈ univ.filter (fun β => ¬ ρ₀ ≤ ρ β), (∑ i ∈ G β, w i a)/n ≤ E*(1/m) := by
    refine (sum_le_card_nsmul _ _ ρ₀ fun β hβ =>
      (hlight β).trans (not_le.mp (mem_filter.mp hβ).2).le).trans ?_
    rw [nsmul_eq_mul]
    have h2 : ((univ.filter fun β => ¬ ρ₀ ≤ ρ β).card:ℝ) ≤ A := by
      refine le_trans ?_ hA
      exact Nat.cast_le.mpr (card_le_univ (univ.filter fun β => ¬ ρ₀ ≤ ρ β))
    calc _ ≤ A*ρ₀ := mul_le_mul_of_nonneg_right h2 hρ₀.le
      _ = _ := by unfold ρ₀; field_simp
  rw [← sum_filter_add_sum_filter_not univ (fun β => ρ₀ ≤ ρ β)]
  have hW0 : 0 ≤ ∑ β, W/b * earned (r3 β) P w :=
    sum_nonneg fun β _ => mul_nonneg (by positivity) (he3 β)
  suffices hK : ∑ β ∈ K, (∑ i ∈ G β, w i a)/n ≤ ∑ β, W/b * earned (r3 β) P w + E*(1/m) by
    calc _ ≤ _ := add_le_add hK hsmall
      _ = _ := by ring
  by_cases hs : ∑ β ∈ K, ρ β < A*ρ₀
  · have h2 : ∑ β ∈ K, (∑ i ∈ G β, w i a)/n ≤ A*ρ₀ :=
      (sum_le_sum fun β _ => hlight β).trans hs.le
    have h3 : A*ρ₀ = E*(1/m) := by unfold ρ₀; field_simp
    linarith
  push Not at hs
  -- the light parts of different blocks belong to different voters
  have hall : ∑ β ∈ K, (∑ i ∈ G β, w i a)/n ≤ welfare w a := by
    unfold welfare
    rw [← sum_div]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    have hd : (K:Set B).PairwiseDisjoint G := by
      intro β _ γ _ hne
      refine disjoint_left.mpr fun i hi hi' => ?_
      exact disjoint_left.mp (hdis β γ hne) (mem_filter.mp hi).2.1 (mem_filter.mp hi').2.1
    rw [← sum_biUnion hd]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (hw i).1 a
  have hwel := welfare_nonneg hw a
  have hkey (β) (hβ : β ∈ K) : u*ρ β*(J.card*u*ρ₀/4)*welfare w a ≤ earned (r3 β) P w := by
    have hβ' : ρ₀ ≤ ρ β := (mem_filter.mp hβ).2
    have h := hr3 β n hn P w hw a (G β) (fun i hi => (mem_filter.mp hi).2.1) (D β)
      (fun i hi => (not_le.mp (mem_filter.mp hi).2.2).le)
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hwel) h
    rw [hk,Nat.cast_one,div_one,one_mul,div_one]
    have hk'' := hk' β
    have hfa : f β ≤ presence P (I β) a := by
      unfold f presence load
      refine div_le_div_of_nonneg_right ?_ hn'.le
      rw [sum_boole]
      refine Nat.cast_le.mpr (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _,?_⟩)
      exact (mem_filter.mp hi).2.1
    have hfρ : f β = k β*ρ β := by unfold ρ; field_simp
    have hy0 : 0 ≤ (u:ℝ)*ρ₀ := by positivity
    have hty : J.card*((u:ℝ)*ρ₀) ≤ 1 := by
      unfold ρ₀
      rw [← mul_assoc,mul_div_assoc',div_le_one (by positivity)]
      exact hcap
    have hx1 : (u:ℝ)/k β * presence P (I β) a ≤ 1 :=
      mul_le_one₀ ((div_le_one hk'').mpr (huk β)) (presence_bounds hn P (I β) a).1
        (presence_bounds hn P (I β) a).2
    have hx : (u:ℝ)*ρ₀ ≤ (u:ℝ)/k β * presence P (I β) a := by
      calc (u:ℝ)*ρ₀ ≤ u*ρ β := by gcongr
        _ = (u:ℝ)/k β*f β := by rw [hfρ]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hfa (by positivity)
    have hhit := (hit_chance hy0 (hx.trans hx1) hty).trans (hit_mono (t:=J.card) hx hx1)
    have hbad : J.card*(((u:ℝ)/k β)^2*D β) ≤ J.card*u*ρ₀/4 := by
      have h2 : ((u:ℝ)/k β)^2*D β ≤ u*ρ₀/4 := by
        have e1 : ((u:ℝ)/k β)^2*D β = u^2*b/(k β*E) := by unfold D; field_simp
        rw [e1]
        unfold ρ₀
        rw [mul_div_assoc',div_div,div_le_div_iff₀ (by positivity) (by positivity)]
        have h3 : b*(4*A*u*m) ≤ A*(4*A*u*m) := mul_le_mul_of_nonneg_right hA (by positivity)
        have h4 := hdeep β
        calc (u:ℝ)^2*b*(A*m*4) = u*(b*(4*A*u*m)) := by ring
          _ ≤ u*(A*(4*A*u*m)) := by gcongr
          _ = u*(4*A^2*u*m) := by ring
          _ ≤ u*(k β*E^2) := by gcongr
          _ = _ := by ring
      exact (mul_le_mul_of_nonneg_left h2 ht.le).trans_eq (by ring)
    calc u*ρ β*(J.card*u*ρ₀/4) ≤ u*ρ β*((1-(1-(u:ℝ)/k β*presence P (I β) a)^J.card) -
          J.card*(((u:ℝ)/k β)^2*D β)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hu'.le (hρ0 β))
          have e : (J.card:ℝ)*(u*ρ₀)/2 = J.card*u*ρ₀/4 + J.card*u*ρ₀/4 := by ring
          linarith
      _ = (u:ℝ)/k β*(k β*ρ β)*(1-(1-(u:ℝ)/k β*presence P (I β) a)^J.card) -
          J.card*(k β*ρ β*(((u:ℝ)/k β)^3*D β)) := thin_factor hk''.ne'
      _ = _ := by rw [← hfρ]
  have hfin : welfare w a ≤ ∑ β, W/b * earned (r3 β) P w := by
    calc welfare w a = W/A*(u*(A*ρ₀)*(J.card*u*ρ₀/4)*welfare w a) :=
          thin_identity hA'.ne' hE.ne' ht.ne' hu'.ne' hm'.ne'
      _ ≤ W/b*(u*(∑ β ∈ K, ρ β)*(J.card*u*ρ₀/4)*welfare w a) := by
          have e1 : W/A ≤ W/b := div_le_div_of_nonneg_left hW.le hb hA
          have e2 : (0:ℝ) ≤ J.card*u*ρ₀/4 := div_nonneg (mul_nonneg (mul_nonneg ht.le hu'.le)
            hρ₀.le) (by norm_num)
          have e3 : (0:ℝ) ≤ u*(A*ρ₀)*(J.card*u*ρ₀/4)*welfare w a :=
            mul_nonneg (mul_nonneg (mul_nonneg hu'.le (mul_nonneg hA'.le hρ₀.le)) e2) hwel
          have e4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs hu'.le) e2) hwel
          exact mul_le_mul e1 e4 e3 (div_nonneg hW.le hb.le)
      _ = W/b*∑ β ∈ K, u*ρ β*(J.card*u*ρ₀/4)*welfare w a := by
          rw [mul_sum,sum_mul,sum_mul]
      _ ≤ W/b*∑ β ∈ K, earned (r3 β) P w :=
          mul_le_mul_of_nonneg_left (sum_le_sum hkey) (by positivity)
      _ ≤ W/b*∑ β, earned (r3 β) P w := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun β _ _ => he3 β
      _ = _ := mul_sum _ _ _
  have : 0 ≤ E*(1/m) := by positivity
  linarith

#print axioms JointRanks.Reading.thin_blocks
end JointRanks.Reading
