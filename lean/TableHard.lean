import HideLists
import TableCost

/-! The elections that hide a name have equal tables of order d. This gives the lower bound
of Theorem 1 for rules that see exact tables. -/
noncomputable section
namespace JointRanks.Hide
open Finset Equiv JointRanks.Reading JointRanks.Rare
open JointRanks.Rankings (Voter)
variable {r L o b m d : ℕ} {k : Fin r → ℕ} {P α : ℕ → ℕ → ℝ} {A : Finset (Fin L)}
variable (R : Room r L o b k P α A) {x : Fin r → ℝ} {y : ℝ}

theorem price_nonneg (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) (θ : Rival k A) : 0 ≤ price x y θ := by
  rcases θ with a | a
  · exact hx _
  · exact hy

include R

/-- All rivals have the same chance for every set of at most d entries. -/
theorem hidden_same (e : Cand k L o ≃ Fin m) (hd : d < A.card)
    (h1 : ∀ j k, j+k+1 ≤ d → A.card*α j k = P (j+1) k) {E : Entries (Fin m)} (hE : E.card ≤ d)
    (θ θ' : Rival k A) : hit (spread k (order b P α A θ)) (shown e b) E =
      hit (spread k (order b P α A θ')) (shown e b) E := by
  by_cases hc : Consistent E
  swap
  · have h2 (w : Voter k × Perm (Fin L) → ℝ) : hit w (shown (m:=m) e b) E = 0 :=
      sum_eq_zero fun v _ => by rw [if_neg fun h => hc (matches_consistent h),mul_zero]
    rw [h2,h2]
  have heq (θ : Rival k A) (N : Finset (Fin L)) (hN : N.card ≤ d) :
      weightOf b P α A θ N = flagW b P A N := by
    rcases θ with a | a
    · rfl
    · exact favor_eq a.2 hd h1 hN
  have key (θ θ' : Rival k A) : blend (k:=k) e b (chance (order b P α A θ)) E ≤
      blend (k:=k) e b (chance (order b P α A θ')) E := by
    have h2 := blend_le (k:=k) (b:=b) (lam:=1) e (Φ:=chance (order b P α A θ))
      (Ψ:=chance (order b P α A θ')) (d:=d) (fun E' hE' hc' => by
        rw [one_mul]
        exact (fill_same R.pool (weight_step R θ) (weight_step R θ')
          (fun N hN => (heq θ N hN).trans (heq θ' N hN).symm) _ E' hE' hc' rfl).le) hc hE
    rwa [one_mul] at h2
  unfold hit
  rw [hit_blend,hit_blend]
  exact le_antisymm (key θ θ') (key θ' θ)

/-- The welfare bound for the elections that hide a name, for one kind of exact counts. -/
theorem hide_data (e : Cand k L o ≃ Fin m) {K : Set (Ballot m → ℤ)}
    (hK : ∀ κ ∈ K, ∀ θ θ' : Rival k A, ∑ v, spread k (order b P α A θ) v*κ (shown e b v) =
      ∑ v, spread k (order b P α A θ') v*κ (shown e b v))
    (h1 : ∀ (θ : Rival k A) (c : Fin L), c ∈ A → weightOf b P α A θ {c} ≤ 1/A.card)
    (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) {W : ℝ} (hW0 : 0 < W)
    (hW : Cap r L o b k A x y (α 0 (b-1)) (1/A.card) W) :
    (Rankings.gain x + y*A.card*solo r b (α 0 (b-1)))/W ≤ dataCost K := by
  classical
  have ho := R.out
  have hm : 0 < m := Fin.pos (e (.inr (.inr ⟨0,ho⟩)))
  refine le_csInf ⟨_,data_nonempty hm K⟩ fun F hF => ?_
  rw [div_le_iff₀ hW0]
  refine (own_total R hx hy).trans ?_
  have hs (θ : Rival k A) (v) : 0 ≤ spread k (order b P α A θ) v := spread_nonneg (order_nonneg R θ) v
  have hs1 (θ : Rival k A) : ∑ v, spread k (order b P α A θ) v = 1 := by
    have := mean_pool (ρ:=order b P α A θ) R.groups fun _ => 1
    simp only [mean,mul_one,order_total R] at this
    exact this
  have hcol := column_max R hx hy (fun θ c hc => h1 θ c hc) hW
  have hmain := data_guarantee (w:=fun θ : Rival k A => spread k (order b P α A θ)) hs hs1
    (B:=shown e b) hK hF (u:=fun θ v c => share b (bar b A θ v) v (e.symm c))
    (fun θ v => share_agrees e R.pool ho (bar_le θ v) v) (fun θ => e (own o θ))
    (price_nonneg hx hy) (U:=W) fun q hq => ?_
  · simp only [Equiv.symm_apply_apply] at hmain
    exact hmain
  · calc _ = ∑ c, q c * ∑ θ : Rival k A, price x y θ *
          ∑ v, spread k (order b P α A θ) v * share b (bar b A θ v) v (e.symm c) := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun v _ => by ring
      _ ≤ ∑ c, q c * W := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hcol (e.symm c)) (hq.1 c)
      _ = W := by rw [← sum_mul,hq.2,one_mul]

omit R in
/-- Exact tables obey the lower bounds for limited draws. -/
theorem tables_hard : Hard fun m _ d => tableCost m d where
  full C h0 h1 := by
    filter_upwards [JointRanks.Rankings.data_lower h0 h1] with m h _ d
    exact h _
  hide {r L o b m d k P α A x y W} R e hd hd1 h1 hx hy hW0 hW _ := by
    refine hide_data R e ?_ (fun θ c hc => ?_) hx hy hW0 hW
    · rintro _ ⟨S,u,hS,rfl⟩ θ θ'
      have h2 (G : Ballot m) : (∀ c ∈ S, G.symm c = u c) ↔ matches_ (S.image fun c => (u c,c)) G := by
        unfold matches_
        simp only [mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
        refine forall_congr' fun c => forall_congr' fun _ => ?_
        rw [Equiv.symm_apply_eq]
        exact eq_comm
      have h3 := hidden_same R e hd h1 (E:=S.image fun c => (u c,c)) (card_image_le.trans hS.le) θ θ'
      unfold hit at h3
      simp only [h2]
      push_cast
      exact h3
    · have h2 : weightOf b P α A θ {c} = flagW b P A {c} := by
        rcases θ with a | a
        · rfl
        · exact favor_eq a.2 hd h1 (by rw [card_singleton]; exact hd1)
      rw [h2]
      exact single_flag R R.block hc

omit R in
/-- Theorem 1, lower bound. -/
theorem table_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ m : ℕ in Filter.atTop, ∀ d : ℕ, 0 < d →
    (1-ε)*(2*√(m*V (Real.log m/(8*(d:ℝ)^2)))) ≤ tableCost m d := by
  filter_upwards [hard_lower tables_hard hε hε1] with m h d hd
  exact h 0 d hd

#print axioms JointRanks.Hide.table_lower
end JointRanks.Hide
