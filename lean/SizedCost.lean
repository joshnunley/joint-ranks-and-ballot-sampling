import DataCost

/-! The cost when the electorate has exactly n voters. -/
noncomputable section
namespace JointRanks.Reading
open Finset Equiv
variable {m n : ℕ}

/-- Factors that some rule attains on all electorates of n voters. -/
def sizedFactors (K : Set (Ballot m → ℤ)) (n : ℕ) : Set ℝ :=
  {F | 0 ≤ F ∧ ∃ q : (Fin n → Ballot m) → Fin m → ℝ, (∀ P, lottery (q P)) ∧
    (∀ P Q, Agree K P Q → q P = q Q) ∧
    ∀ P : Fin n → Ballot m, ∀ u : Fin n → Fin m → ℝ, (∀ i, agrees (P i) (u i)) →
      ∀ a, welfare u a ≤ F * ∑ c, q P c * welfare u c}

/-- The best guarantee for n voters. -/
def sizedCost (K : Set (Ballot m → ℤ)) (n : ℕ) : ℝ := sInf (sizedFactors K n)

variable {K K' : Set (Ballot m → ℤ)}

theorem data_sized (hn : 0 < n) : dataFactors K ⊆ sizedFactors K n := fun _ hF =>
  ⟨hF.1,hF.2 n hn⟩

theorem sized_below (K : Set (Ballot m → ℤ)) (n : ℕ) : BddBelow (sizedFactors K n) :=
  ⟨0,fun _ h => h.1⟩

theorem sized_nonempty (hm : 0 < m) (hn : 0 < n) (K : Set (Ballot m → ℤ)) :
    (m:ℝ) ∈ sizedFactors K n := data_sized hn (data_nonempty hm K)

theorem sized_le (hm : 0 < m) (hn : 0 < n) : sizedCost K n ≤ dataCost K :=
  csInf_le_csInf (sized_below _ _) ⟨_,data_nonempty hm K⟩ (data_sized hn)

theorem sized_mono (hm : 0 < m) (hn : 0 < n)
    (h : ∀ P Q : Fin n → Ballot m, Agree K' P Q → Agree K P Q) : sizedCost K' n ≤ sizedCost K n := by
  refine csInf_le_csInf (sized_below _ _) ⟨_,sized_nonempty hm hn K⟩ fun F hF => ⟨hF.1,?_⟩
  obtain ⟨q,h1,h2,h3⟩ := hF.2
  exact ⟨q,h1,fun P Q hPQ => h2 P Q (h P Q hPQ),h3⟩

/-- The bound from elections with the same data. Voters may have any index type. -/
theorem sized_columns {Θ J : Type} [Fintype Θ] [Nonempty Θ] [Fintype J] (hJ : Fintype.card J = n)
    {P : Θ → J → Ballot m} {u : Θ → J → Fin m → ℝ} (hu : ∀ θ j, agrees (P θ j) (u θ j))
    (hK : ∀ κ ∈ K, ∀ θ θ', ∑ j, κ (P θ j) = ∑ j, κ (P θ' j)) (a : Θ → Fin m) {z : Θ → ℝ}
    (hz : ∀ θ, 0 ≤ z θ) {W F : ℝ} (hW : ∀ c, ∑ θ, z θ * ∑ j, u θ j c ≤ W)
    (hF : F ∈ sizedFactors K n) : ∑ θ, z θ * ∑ j, u θ j (a θ) ≤ F * W := by
  classical
  obtain ⟨θ₀⟩ := (inferInstance : Nonempty Θ)
  let e : Fin n ≃ J := (Fintype.equivFinOfCardEq hJ).symm
  obtain ⟨hF0,q,h1,h2,h3⟩ := hF
  have hsame (θ) : q (fun i => P θ (e i)) = q (fun i => P θ₀ (e i)) := by
    refine h2 _ _ fun κ hκ => ?_
    rw [Equiv.sum_comp e fun j => κ (P θ j),Equiv.sum_comp e fun j => κ (P θ₀ j)]
    exact hK κ hκ θ θ₀
  set Q := q (fun i => P θ₀ (e i))
  have hQ : lottery Q := h1 _
  have hw (θ c) : welfare (fun i => u θ (e i)) c = (∑ j, u θ j c)/n := by
    unfold welfare
    rw [Equiv.sum_comp e fun j => u θ j c]
  have h4 (θ) : ∑ j, u θ j (a θ) ≤ F * ∑ c, Q c * ∑ j, u θ j c := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have : IsEmpty J := Fintype.card_eq_zero_iff.mp (hJ.trans h)
      simp
    have hn : (0:ℝ) < n := Nat.cast_pos.mpr h
    have h5 := h3 (fun i => P θ (e i)) (fun i => u θ (e i)) (fun i => hu θ _) (a θ)
    rw [hsame θ] at h5
    simp only [hw,mul_div_assoc'] at h5
    rw [← sum_div,mul_div_assoc'] at h5
    exact (div_le_div_iff_of_pos_right hn).mp h5
  calc _ ≤ ∑ θ, z θ * (F * ∑ c, Q c * ∑ j, u θ j c) :=
        sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h4 θ) (hz θ)
    _ = F * ∑ c, Q c * ∑ θ, z θ * ∑ j, u θ j c := by
        simp only [mul_sum (s:=(univ : Finset (Fin m)))]
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [mul_sum,mul_sum]
        exact sum_congr rfl fun θ _ => by ring
    _ ≤ F * ∑ c, Q c * W := mul_le_mul_of_nonneg_left
        (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hW c) (hQ.1 c)) hF0
    _ = F * W := by rw [← sum_mul,hQ.2,one_mul]

/-- No rule has a factor below one. -/
theorem sized_one (hm : 0 < m) (hn : 0 < n) (K : Set (Ballot m → ℤ)) : 1 ≤ sizedCost K n := by
  refine le_csInf ⟨_,sized_nonempty hm hn K⟩ fun F hF => ?_
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h := sized_columns (Θ:=Unit) (J:=Fin n) (by simp) (P:=fun _ _ => Equiv.refl _)
    (u:=fun _ _ _ => (1:ℝ)/m)
    (fun _ _ => ⟨fun _ => by positivity,by simp [hp.ne'],fun _ _ _ => le_rfl⟩)
    (fun _ _ _ _ => rfl) (fun _ => ⟨0,hm⟩) (z:=fun _ => 1) (fun _ => zero_le_one)
    (W:=n/m) (fun c => by simp [div_eq_mul_inv]) hF
  simp only [univ_unique,sum_const,card_singleton,one_smul,card_univ,Fintype.card_fin,
    nsmul_eq_mul,one_mul,mul_one_div] at h
  have h2 : (0:ℝ) < n/m := div_pos (Nat.cast_pos.mpr hn) hp
  exact (le_mul_iff_one_le_left h2).mp h

/-- The favorite of a random voter has factor n. -/
theorem sized_voters (hm : 0 < m) (hn : 0 < n) {d : ℕ} (hd : d = 1) (h : tableStats m d ⊆ K) :
    sizedCost K n ≤ n := by
  classical
  subst hd
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let o : Fin m := ⟨0,hm⟩
  refine csInf_le (sized_below _ _) ⟨hn'.le,fun P c => (∑ i, if P i o = c then (1:ℝ) else 0)/n,
    fun P => ⟨fun c => ?_,?_⟩,fun P Q hPQ => funext fun c => ?_,fun P u hu a => ?_⟩
  · exact div_nonneg (sum_nonneg fun i _ => by split <;> norm_num) hn'.le
  · rw [← sum_div,sum_comm]
    simp [hn'.ne']
  · have h1 := hPQ _ (h ⟨{c},fun _ => o,card_singleton c,rfl⟩)
    simp only [mem_singleton,forall_eq,Equiv.symm_apply_eq] at h1
    have h2 (P : Fin n → Ballot m) : ∑ i, (if P i o = c then (1:ℝ) else 0) =
        ((∑ i, if c = P i o then 1 else 0 : ℤ):ℝ) := by
      push_cast
      exact sum_congr rfl fun i _ => by simp only [eq_comm]
    simp only [h2]
    rw [h1]
  · have h1 : ∑ c, (∑ i, if P i o = c then (1:ℝ) else 0)/n * welfare u c =
        (∑ i, welfare u (P i o))/n := by
      simp only [div_mul_eq_mul_div,sum_mul]
      rw [← sum_div,sum_comm]
      simp
    rw [h1,mul_div_cancel₀ _ hn'.ne']
    unfold welfare
    rw [← sum_div]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hn'.le
    refine le_trans ?_ (single_le_sum (fun j _ => (hu j).1 _) (mem_univ i))
    have h2 := (hu i).2.2 o ((P i).symm a) (Nat.zero_le _)
    simpa using h2

#print axioms JointRanks.Reading.sized_columns
#print axioms JointRanks.Reading.sized_one
#print axioms JointRanks.Reading.sized_voters
end JointRanks.Reading
