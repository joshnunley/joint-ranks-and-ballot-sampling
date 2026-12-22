import Intersect

/-! Covers of sets of ranks, their composition, and one block of ranks read
through uniform subsets of positions. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {T m : ℕ} {limit : Asked T m → Prop}

/-- Weighted rules of total mass at most M cover the utilities at the ranks in I. -/
def Covered (T m : ℕ) (limit : Asked T m → Prop) (M : ℝ) (I : Finset (Fin m)) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (D : Z → ℝ) (r : Z → Rule T m limit), (∀ z, (r z).Early) ∧
    (∀ z, 0 ≤ D z) ∧
    ∑ z, D z ≤ M ∧ ∀ n : ℕ, 0 < n → ∀ (P : Fin n → Ballot m) (u : Fin n → Fin m → ℝ),
      (∀ i, agrees (P i) (u i)) → ∀ a, part P u I a ≤ ∑ z, D z * earned (r z) P u

theorem Covered.mono {M M' : ℝ} {I I' : Finset (Fin m)} (h : Covered T m limit M I)
    (hM : M ≤ M') (hI : I' ⊆ I) : Covered T m limit M' I' := by
  obtain ⟨Z,_,D,r,he,hD,hs,hc⟩ := h
  refine ⟨Z,_,D,r,he,hD,hs.trans hM,fun n hn P u hu a => le_trans ?_ (hc n hn P u hu a)⟩
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  by_cases hi : (P i).symm a ∈ I'
  · simp [hi,hI hi]
  · rw [if_neg hi]; split; exacts [(hu i).1 a,le_rfl]

theorem Covered.sum {L : Type} (s : Finset L) {M : L → ℝ} {I : L → Finset (Fin m)}
    {U : Finset (Fin m)} (h : ∀ l ∈ s, Covered T m limit (M l) (I l))
    (hU : ∀ r ∈ U, ∃ l ∈ s, r ∈ I l) : Covered T m limit (∑ l ∈ s, M l) U := by
  classical
  choose! Z hZ D r he hD hs hc using h
  have h0 (l : s) := hD l.1 l.2
  let _ (l : s) : Fintype (Z l.1) := hZ l.1 l.2
  refine ⟨Σ l : s, Z l.1,inferInstance,fun e => D e.1.1 e.2,fun e => r e.1.1 e.1.2 e.2,
    fun e => he e.1.1 e.1.2 e.2,fun e => h0 e.1 e.2,?_,fun n hn P u hu a => ?_⟩
  · rw [Fintype.sum_sigma,← sum_coe_sort s M]
    exact sum_le_sum fun l _ => hs l.1 l.2
  · rw [Fintype.sum_sigma]
    refine le_trans ?_ (sum_le_sum fun (l : s) _ => hc l.1 l.2 n hn P u hu a)
    rw [sum_coe_sort s fun l => part P u (I l) a]
    unfold part
    rw [← sum_div,sum_comm]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    by_cases hi : (P i).symm a ∈ U
    · obtain ⟨l,hl,hr⟩ := hU _ hi
      have h := single_le_sum (f:=fun l => if (P i).symm a ∈ I l then u i a else 0)
        (fun l _ => by split; exacts [(hu i).1 a,le_rfl]) hl
      simpa [hr,hi] using h
    · rw [if_neg hi]
      exact sum_nonneg fun l _ => by split; exacts [(hu i).1 a,le_rfl]

theorem Covered.add {M M' : ℝ} {I I' U : Finset (Fin m)} (h : Covered T m limit M I)
    (h' : Covered T m limit M' I') (hU : U ⊆ I ∪ I') : Covered T m limit (M+M') U := by
  have := Covered.sum (T:=T) (limit:=limit) (univ : Finset Bool)
    (M:=fun b => if b then M else M') (I:=fun b => if b then I else I') (U:=U)
    (by rintro (_|_) _; exacts [h',h])
    (fun r hr => by
      rcases mem_union.mp (hU hr) with h | h
      · exact ⟨true,mem_univ _,h⟩
      · exact ⟨false,mem_univ _,h⟩)
  simpa using this

theorem Covered.nonneg {M : ℝ} {I : Finset (Fin m)} (h : Covered T m limit M I) : 0 ≤ M := by
  obtain ⟨Z,_,D,r,he,hD,hs,_⟩ := h
  exact (sum_nonneg fun z _ => hD z).trans hs

theorem Covered.factor (hm : 0 < m) {M : ℝ} (h : Covered T m limit M univ) :
    M ∈ earlyFactors T m limit := by
  obtain ⟨Z,_,D,r,he,hD,hs,hc⟩ := h
  have hpos : 0 < ∑ z, D z := by
    by_contra hz
    have hz : ∀ z, D z = 0 := fun z =>
      (sum_eq_zero_iff_of_nonneg fun z _ => hD z).mp
        (le_antisymm (not_lt.mp hz) (sum_nonneg fun z _ => hD z)) z (mem_univ z)
    let c : Fin m := ⟨0,hm⟩
    let u : Fin 1 → Fin m → ℝ := fun _ a => if a = c then 1 else 0
    have hu : ∀ i, agrees ((fun _ => 1 : Fin 1 → Ballot m) i) (u i) := fun _ =>
      ⟨fun a => by unfold u; split <;> norm_num,by simp [u],fun i j hij => by
        by_cases hj : j = c
        · have : i = c := le_antisymm (hj ▸ hij) (Nat.zero_le _)
          simp [u,hj,this]
        · simp only [u,Equiv.Perm.coe_one,id_eq,if_neg hj]; split <;> norm_num⟩
    have := hc 1 one_pos _ u hu c
    simp [part,hz,u] at this
    linarith
  refine ⟨(sum_nonneg fun z _ => hD z).trans hs,fun n hn => ⟨mixture D hD hpos r,mixture_early hD hpos he,?_⟩⟩
  intro P u hu a
  have h1 := cover hD hpos r (n:=n) (fun P u hu a => by
    have := hc n hn P u hu a
    simpa [part,welfare] using this) P u hu a
  exact h1.trans (mul_le_mul_of_nonneg_right hs (earned_nonneg _ hu))

theorem Covered.uniform_tail (hm : 0 < m) (h0 : limit fun _ => ∅) {k : ℕ} (hk : 0 < k)
    {I : Finset (Fin m)} (h : ∀ r ∈ I, k ≤ r.val) : Covered T m limit (m/k) I := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨r,he,hr⟩ := uniform_rule (T:=T) (limit:=limit) hm h0
  refine ⟨Unit,inferInstance,fun _ => m/k,fun _ => r,fun _ => he,fun _ => by positivity,by simp,
    fun n hn P u hu a => ?_⟩
  simp only [Fintype.sum_unique,hr n hn P u hu]
  refine (tail_part hn hu hk h a).trans_eq (by field_simp)

theorem Covered.harmonic (hm : 0 < m) (h0 : limit fun _ => ∅) (j : Fin T)
    (h1 : ∀ r : Fin m, limit fun i => if i = j then {r} else ∅) {I : Finset (Fin m)}
    (hI : I.Nonempty) : Covered T m limit √((m:ℝ) * harmonicMass I) I := by
  obtain ⟨r,he,hr⟩ := single_rule j h1 _ (harmonic_lottery hI)
  obtain ⟨r',he',hr'⟩ := uniform_rule (T:=T) (limit:=limit) hm h0
  refine ⟨Bool,inferInstance,fun _ => √((m:ℝ) * harmonicMass I)/2,fun b => if b then r else r',
    fun b => by cases b; exacts [he',he],fun _ => by positivity,by rw [Fintype.sum_bool,add_halves],fun n hn P u hu a => ?_⟩
  simp only [Fintype.sum_bool,if_true,hr n hn P u,Bool.false_eq_true,if_false,hr' n hn P u hu]
  exact harmonic_cover hm hu hI a

section subsets
variable {I : Finset (Fin m)} {k u : ℕ}

theorem subset_count {A : Type} [DecidableEq A] {I Q : Finset A} (hQ : Q ⊆ I) {u : ℕ}
    (hu : Q.card ≤ u) :
    ((powersetCard u I).filter (Q ⊆ ·)).card = (I.card - Q.card).choose (u - Q.card) := by
  rw [← card_sdiff_of_subset hQ,← card_powersetCard]
  refine card_nbij' (· \ Q) (· ∪ Q) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter,Set.mem_ofPred_eq,mem_powersetCard] at hS
    simp only [mem_coe,mem_powersetCard]
    exact ⟨sdiff_subset_sdiff hS.1.1 le_rfl,by rw [card_sdiff_of_subset hS.2,hS.1.2]⟩
  · intro S hS
    simp only [mem_coe,mem_powersetCard] at hS
    simp only [coe_filter,Set.mem_ofPred_eq,mem_powersetCard]
    refine ⟨⟨union_subset (hS.1.trans sdiff_subset) hQ,?_⟩,subset_union_right⟩
    rw [card_union_of_disjoint (disjoint_of_subset_left hS.1 sdiff_disjoint),hS.2]
    omega
  · intro S hS
    simp only [coe_filter,Set.mem_ofPred_eq] at hS
    exact sdiff_union_of_subset hS.2
  · intro S hS
    simp only [mem_coe,mem_powersetCard] at hS
    exact union_sdiff_cancel_right (disjoint_of_subset_left hS.1 sdiff_disjoint)

abbrev Windows (I : Finset (Fin m)) (u : ℕ) := {S // S ∈ powersetCard u I}

def windowWeight (I : Finset (Fin m)) (u : ℕ) (_ : Windows I u) : ℝ := 1/(I.card.choose u)

theorem window_total (hu : u ≤ I.card) : ∑ z, windowWeight I u z = 1 := by
  have : (0:ℝ) < I.card.choose u := Nat.cast_pos.mpr (Nat.choose_pos hu)
  simp only [windowWeight,sum_const,card_univ,Fintype.card_coe,card_powersetCard,nsmul_eq_mul]
  field_simp

theorem window_mass (Q : Finset (Fin m)) :
    (∑ z : Windows I u, windowWeight I u z * if Q ⊆ z.1 then 1 else 0) =
      (((powersetCard u I).filter (Q ⊆ ·)).card : ℝ) / I.card.choose u := by
  refine (sum_coe_sort (powersetCard u I) fun S =>
    1/(I.card.choose u : ℝ) * if Q ⊆ S then 1 else 0).trans ?_
  rw [← mul_sum,sum_boole]
  ring

theorem window_inclusion (h0 : 0 < u) (hu : u ≤ I.card) (r : Fin m) :
    inclusion (windowWeight I u) Subtype.val r = if r ∈ I then (u:ℝ)/I.card else 0 := by
  have hc : (0:ℝ) < I.card.choose u := Nat.cast_pos.mpr (Nat.choose_pos hu)
  have hk : (0:ℝ) < I.card := Nat.cast_pos.mpr (h0.trans_le hu)
  split
  · rename_i hr
    have h := window_mass (I:=I) (u:=u) {r}
    simp only [singleton_subset_iff] at h
    rw [show inclusion (windowWeight I u) Subtype.val r =
      ∑ z : Windows I u, windowWeight I u z * if r ∈ z.1 then 1 else 0 from
        sum_congr rfl fun z _ => by congr]
    rw [h]
    have hn := subset_count (singleton_subset_iff.mpr hr) (u:=u) (by simpa using Nat.succ_le_of_lt h0)
    simp only [singleton_subset_iff,card_singleton] at hn
    rw [hn,div_eq_div_iff hc.ne' hk.ne']
    have := Nat.add_one_mul_choose_eq (I.card-1) (u-1)
    rw [Nat.sub_add_cancel (h0.trans_le hu),Nat.sub_add_cancel h0] at this
    have := congrArg (Nat.cast : ℕ → ℝ) this
    push_cast at this
    linarith
  · rename_i hr
    refine sum_eq_zero fun z _ => ?_
    rw [if_neg fun h => hr ((mem_powersetCard.mp z.2).1 h),mul_zero]

theorem window_pairing (h0 : 0 < u) (hu : u ≤ I.card) {r s : Fin m} (hrs : r ≠ s) :
    pairing (windowWeight I u) Subtype.val r s ≤
      if r ∈ I ∧ s ∈ I then ((u:ℝ)/I.card)^2 else 0 := by
  have hc : (0:ℝ) < I.card.choose u := Nat.cast_pos.mpr (Nat.choose_pos hu)
  have hk : (0:ℝ) < I.card := Nat.cast_pos.mpr (h0.trans_le hu)
  split
  · rename_i hr
    have hQ : ({r,s} : Finset (Fin m)) ⊆ I := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx
      · exact hr.1
      · rw [mem_singleton.mp hx]; exact hr.2
    have h := window_mass (I:=I) (u:=u) {r,s}
    rw [show pairing (windowWeight I u) Subtype.val r s =
      ∑ z : Windows I u, windowWeight I u z * if {r,s} ⊆ z.1 then 1 else 0 from
        sum_congr rfl fun z _ => by simp only [insert_subset_iff,singleton_subset_iff]]
    rw [h]
    have h2 : 2 ≤ I.card := by rw [← card_pair hrs]; exact card_le_card hQ
    rcases Nat.lt_or_ge u 2 with h1 | h1
    · have : (powersetCard u I).filter ({r,s} ⊆ ·) = ∅ := by
        rw [filter_eq_empty_iff]
        intro S hS hs
        have := card_le_card hs
        rw [card_pair hrs,(mem_powersetCard.mp hS).2] at this
        omega
      rw [this,card_empty,Nat.cast_zero,zero_div]
      positivity
    · have hn := subset_count hQ (u:=u) (by rw [card_pair hrs]; exact h1)
      rw [card_pair hrs] at hn
      obtain ⟨k,hk'⟩ := Nat.exists_eq_add_of_le h2
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h1
      rw [hn]
      have hkv : v ≤ k := by omega
      have e1 := Nat.add_one_mul_choose_eq (k+1) (v+1)
      have e2 := Nat.add_one_mul_choose_eq k v
      have e1 := congrArg (Nat.cast : ℕ → ℝ) e1
      have e2 := congrArg (Nat.cast : ℕ → ℝ) e2
      push_cast at e1 e2
      have hk1 : (I.card:ℝ) = k+2 := by rw [hk']; push_cast; ring
      have hu1 : (u:ℝ) = v+2 := by rw [hv]; push_cast; ring
      have hle : (v:ℝ) ≤ k := by exact_mod_cast hkv
      have hv0 : (0:ℝ) ≤ v := Nat.cast_nonneg v
      rw [hk1,hu1] at *
      rw [show I.card - 2 = k by omega,show u - 2 = v by omega]
      rw [show I.card.choose u = (k+1+1).choose (v+1+1) by rw [hk',hv]; congr 1 <;> ring] at hc ⊢
      rw [div_pow,div_le_div_iff₀ hc (by positivity)]
      have e3 : ((k:ℝ)+2)*((k+1)*(k.choose v)) = (k+1+1).choose (v+1+1) * (v+2)*(v+1) := by
        rw [e2]; linear_combination ((v:ℝ)+1) * e1
      have hkey : ((k:ℝ)+2)*(v+1) ≤ (v+2)*(k+1) := by nlinarith
      have hp : (0:ℝ) < k+1 := by linarith
      rw [← mul_le_mul_iff_right₀ hp]
      calc ((k:ℝ)+1)*((k.choose v)*(k+2)^2) = (k+2)*((k+2)*((k+1)*(k.choose v))) := by ring
        _ = ((k:ℝ)+2)*(v+1) * ((v+2)*(k+1+1).choose (v+1+1)) := by rw [e3]; ring
        _ ≤ (v+2)*(k+1) * ((v+2)*(k+1+1).choose (v+1+1)) :=
          mul_le_mul_of_nonneg_right hkey (by positivity)
        _ = _ := by ring
  · rename_i hr
    refine le_of_eq (sum_eq_zero fun z _ => ?_)
    rw [if_neg fun h => hr ⟨(mem_powersetCard.mp z.2).1 h.1,(mem_powersetCard.mp z.2).1 h.2⟩,
      mul_zero]

end subsets

#print axioms JointRanks.Reading.Covered.factor
#print axioms JointRanks.Reading.window_inclusion
#print axioms JointRanks.Reading.window_pairing
end JointRanks.Reading
