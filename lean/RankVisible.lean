import RankCost

/-! The indicator at the distinguished position is essential. Each charge
for a candidate is the sum of these indicators times position charges. -/
noncomputable section
namespace JointRanks
section
open Finset Classical
variable {m r n D d : ℕ} [NeZero m] {A Ω : Type} [Fintype Ω]
    (B : Fin m ≃ A) (y : A → ℝ) (a : A) (k : Fin m)

def through (r : ℕ) (k : Fin m) (i : Fin (r+1)) :=
  if i.val < r then pos m i.val else k

def betweenRanks (r : ℕ) (k : Fin m) :=
  (range (k.val-r)).image (fun i => pos m (r+i))

theorem through_sum :
    (∑ i : Fin r, y ((B ∘ through r k) i.castSucc)) = collected (ranked B y) r := by
  rw [collected, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [through,ranked,i.isLt]

theorem between_sum (g : A → ℝ) :
    (∑ t ∈ betweenRanks r k, g (B t)) =
      collected (fun i => g (B (pos m (r+i)))) (k.val-r) := by
  unfold betweenRanks collected
  rw [sum_image]
  intro i hi j hj he
  have h (b : ℕ) (hb : b ∈ range (k.val-r)) : r+b < m := by
    have := mem_range.mp hb
    omega
  have hv := congrArg Fin.val he
  dsimp only at hv
  rw [pos_val (h i hi),pos_val (h j hj)] at hv
  omega

def atName (D r n : ℕ) (y : A → ℝ) (a : A) (k : Fin m) (B : Fin m ≃ A) :=
  if B k = a then rankCharge D r n (ranked B y) k.val else 0

theorem at_initial (hk : k.val < r) :
    atName D r n y a k B =
      (if (B ∘ through k.val k) (Fin.last k.val) = a then
        max (1 - ∑ i : Fin (k.val+1), y ((B ∘ through k.val k) i)) 0 /
          ((k.val:ℝ)+1) else 0) := by
  have he : through k.val k = fun i => pos m i.val := by
    funext i
    unfold through
    split
    · rfl
    next h =>
      have hi : i.val = k.val := by omega
      rw [hi,pos_fin]
  rw [atName,rankCharge,if_pos hk,he,collected,← Fin.sum_univ_eq_sum_range]
  simp only [Function.comp_apply,Fin.val_last,pos_fin,ranked]

theorem at_tail (hk : r ≤ k.val) (hj : k.val < r+n) :
    atName D r n y a k B =
      rival (degreeAt D ((k.val:ℝ)+1)) y a ((k.val:ℝ)+1) (through r k)
        (betweenRanks r k) B := by
  have he : (B ∘ through r k) (Fin.last r) = B k := by simp [through]
  simp only [atName,rankCharge,if_neg (not_lt.mpr hk),if_pos hj,rival,he,prefixResidual,
    through_sum,between_sum (g:=fun t => factor (max (1-collected (ranked B y) r) 0) (y t))]
  simp only [ranked,pos_fin]

theorem bill_at_sum :
    bill D r n B y a = ∑ i : Fin m, atName D r n y a i B := by
  simp only [atName,← B.eq_symm_apply,bill,sum_ite_eq',mem_univ,if_true]

variable [Fintype A] (b : Ω → Fin m ≃ A) (p q : Ω → ℝ)

theorem position_visible (hd : 0 < D) (hu : r+D ≤ d)
    (hm : d ≤ Fintype.card A) (h : exactTables b p q d) :
    (∑ ω, p ω * atName D r n y a k (b ω)) =
      ∑ ω, q ω * atName D r n y a k (b ω) := by
  by_cases hk : k.val < r
  · simp_rw [at_initial _ y a k hk]
    let F (v : Fin (k.val+1) → A) :=
      if v (Fin.last k.val) = a then max (1 - ∑ i, y (v i)) 0 / ((k.val:ℝ)+1) else 0
    exact observable b p q (marginal b p q hm h) (by rw [Fintype.card_fin]; omega)
      (through k.val k) F
  by_cases hj : k.val < r+n
  · simp_rw [at_tail _ y a k (le_of_not_gt hk) hj]
    obtain ⟨hs,hs',_⟩ := degree_bounds hd (by positivity : 0 < (k.val:ℝ)+1)
    exact rival_visible b p q hm h hs (by omega) y a _ (through r k) _
  simp [atName,rankCharge,hk,hj]

theorem bill_visible (hd : 0 < D) (hu : r+D ≤ d)
    (hm : d ≤ Fintype.card A) (h : exactTables b p q d) :
    avg p (fun ω => bill D r n (b ω) y) = avg q (fun ω => bill D r n (b ω) y) := by
  funext i
  simp only [avg,bill_at_sum,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun j _ => position_visible y i j b p q hd hu hm h

end

#print axioms through_sum
#print axioms between_sum
#print axioms at_initial
#print axioms at_tail
#print axioms bill_at_sum
#print axioms position_visible
#print axioms bill_visible
end JointRanks
