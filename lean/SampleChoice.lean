import RankWelfare

/-! A variational description of the online rule. The cap K is 1 for a
ballot prefix and 2 for the signed updates. A common threshold truncates
the scores. Extra mass may be placed on a saturated coordinate. -/
noncomputable section
namespace JointRanks
open Finset
variable {A : Type} [Fintype A] [Nonempty A] {K l : ℝ}

def chargeFee (K x : ℝ) := if x ≤ K then x^2/2 else K*x-K^2/2

def balance (K l : ℝ) (q : A → ℝ) (v : ℝ × (A → ℝ)) : Prop :=
  (∀ i, 0 ≤ v.2 i) ∧ (∑ i, v.2 i) = l ∧
  ∀ i, q i-v.1 ≤ K ∧ max (q i-v.1) 0 ≤ v.2 i ∧
    (max (q i-v.1) 0 = v.2 i ∨ q i-v.1 = K)

theorem balance_exists (K : ℝ) (hl : 0 < l) (q : A → ℝ) :
    ∃ v, balance K l q v := by
  classical
  obtain ⟨a,ha,best⟩ := exists_max_image univ q univ_nonempty
  let g (x : ℝ) := ∑ i, max (q i-x) 0
  have hcont : Continuous g := continuous_finsetSum univ fun i _ =>
    (continuous_const.sub continuous_id).max continuous_const
  have hi : g (q a) ≤ l := by
    have hz (i) : max (q i-q a) 0 = 0 := max_eq_right (sub_nonpos.mpr (best i (mem_univ i)))
    simpa [g,hz] using hl.le
  have lo : l ≤ g (q a-l) := by
    refine le_trans ?_ (single_le_sum (f:=fun i => max (q i-(q a-l)) 0)
      (fun _ _ => le_max_right _ _) ha)
    exact le_max_of_le_left (by linarith)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc' (sub_le_self (q a) hl.le)
    hcont.continuousOn (show l ∈ Set.Icc (g (q a)) (g (q a-l)) from ⟨hi,lo⟩)
  let θ := max t (q a-K)
  have hθ : g θ ≤ l := by
    rw [← ht]
    exact sum_le_sum fun _ _ => max_le_max (sub_le_sub_left (le_max_left _ _) _) le_rfl
  have he : g θ = l ∨ q a-θ = K := by
    rcases max_choice t (q a-K) with e|e
    · exact Or.inl (by rw [show θ = t from e,ht])
    · exact Or.inr (by unfold θ; linarith)
  let y (i : A) := max (q i-θ) 0 + if i = a then l-g θ else 0
  refine ⟨(θ,y),?_,?_,?_⟩
  · intro i
    apply add_nonneg (le_max_right _ _)
    split <;> linarith
  · change (∑ i, y i) = l
    simp only [y,sum_add_distrib,sum_ite_eq',mem_univ,if_true]
    change g θ + (l-g θ) = l
    ring
  · intro i
    have ht' : q a-K ≤ θ := le_max_right _ _
    change q i-θ ≤ K ∧ max (q i-θ) 0 ≤ y i ∧ (max (q i-θ) 0 = y i ∨ q i-θ = K)
    refine ⟨by linarith [best i (mem_univ i)], le_add_of_nonneg_right ?_,?_⟩
    · split <;> linarith
    by_cases h : i = a
    · subst i
      rcases he with he|he
      · exact Or.inl (by simp [y,he])
      exact Or.inr he
    · exact Or.inl (by simp [y,h])

def selected (K l : ℝ) (q : A → ℝ) : ℝ × (A → ℝ) :=
  if h : 0 ≤ K ∧ 0 < l then Classical.choose (balance_exists K h.2 q) else (0,0)

def predict (K l : ℝ) (q : A → ℝ) := (selected K l q).2

theorem selection (hK : 0 ≤ K) (hl : 0 < l) (q : A → ℝ) :
    balance K l q (selected K l q) := by
  rw [selected,dif_pos (And.intro hK hl)]
  exact Classical.choose_spec (balance_exists K hl q)

def shadow (x : ℝ) := (max x 0)^2/2

theorem fee_bound {x a : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) (ha : a ≤ K) :
    x*a - chargeFee K x ≤ shadow a := by
  have he := mul_le_mul_of_nonneg_left (le_max_left a (0:ℝ)) hx
  have hs := sq_nonneg (x-max a 0)
  unfold chargeFee shadow
  split
  · linarith
  next h =>
    nlinarith [mul_nonneg (show 0 ≤ x-K by linarith) (sub_nonneg.mpr ha),
      mul_le_mul_of_nonneg_left (le_max_left a (0:ℝ)) hK, sq_nonneg (K-max a 0)]

theorem fee_exact {x a : ℝ} (hK : 0 ≤ K) (ha : a ≤ K)
    (h : max a 0 ≤ x) (he : max a 0 = x ∨ a = K) :
    x*a - chargeFee K x = shadow a := by
  rcases he with rfl|rfl
  · rw [chargeFee,if_pos (max_le ha hK),shadow]
    rcases le_total 0 a with h'|h'
    · rw [max_eq_left h']; ring
    · rw [max_eq_right h']; ring
  rw [max_eq_left hK] at h
  rw [shadow,max_eq_left hK,chargeFee]
  split
  next h' => rw [le_antisymm h' h]; ring
  ring

#print axioms balance_exists
#print axioms selection
#print axioms fee_bound
#print axioms fee_exact
end JointRanks
