import SizeColumn
import Mathlib.Data.Int.CardIntervalMod

/-! The fillers of all rounds follow one cyclic list, so no filler is near the top too often.
Then a finite lower bound for a prescribed number of voters. -/
noncomputable section
namespace JointRanks.Size
open Finset Equiv JointRanks.Reading
variable {g b u R P : ℕ}

theorem residue_count (hP : 0 < P) (A L v : ℕ) :
    (((Ico A (A+L)).filter fun n => n % P = v % P).card:ℝ) ≤ (L:ℝ)/P+1 := by
  have h1 := Nat.Ico_filter_modEq_card A (A+L) hP v
  have h2 : ((Ico A (A+L)).filter fun n => n % P = v % P) =
      (Ico A (A+L)).filter fun n => n ≡ v [MOD P] := rfl
  rw [h2]
  have hp : (0:ℚ) < P := Nat.cast_pos.mpr hP
  have h3 : (((Ico A (A+L)).filter fun n => n ≡ v [MOD P]).card:ℚ) ≤ (L:ℚ)/P+1 := by
    have h4 : (((Ico A (A+L)).filter fun n => n ≡ v [MOD P]).card:ℚ) =
        ((max (⌈(((A+L:ℕ):ℚ)-v)/P⌉-⌈((A:ℚ)-v)/P⌉) 0 : ℤ):ℚ) := by
      rw [← h1]; push_cast; rfl
    rw [h4]
    push_cast
    refine max_le ?_ (by positivity)
    have h5 := Int.ceil_lt_add_one (((A:ℚ)+L-v)/P)
    have h6 := Int.le_ceil (((A:ℚ)-v)/P)
    have h7 : ((A:ℚ)+L-v)/P = ((A:ℚ)-v)/P+L/P := by rw [← add_div]; ring_nf
    linarith
  have h4 : (((((Ico A (A+L)).filter fun n => n ≡ v [MOD P]).card:ℚ)):ℝ) ≤ (((L:ℚ)/P+1:ℚ):ℝ) :=
    Rat.cast_le.mpr h3
  push_cast at h4
  exact h4

/-- Entry x of list s in the cyclic order. Names from P on stay in place. -/
def cyclic (hPu : P ≤ u) (w s : ℕ) (x : Fin u) : Fin u :=
  if h : x.val < P then ⟨(x.val*w+s)%P,(Nat.mod_lt _ (by omega)).trans_le hPu⟩ else x

theorem cyclic_val (hPu : P ≤ u) (w s : ℕ) (x : Fin u) :
    (cyclic hPu w s x).val = if x.val < P then (x.val*w+s)%P else x.val := by
  unfold cyclic; split <;> rfl

theorem cyclic_injective (hPu : P ≤ u) {w : ℕ} (hc : P.Coprime w) (s : ℕ) :
    Function.Injective (cyclic hPu w s) := by
  intro x y h
  have h1 := congrArg Fin.val h
  rw [cyclic_val,cyclic_val] at h1
  refine Fin.ext ?_
  by_cases hx : x.val < P <;> by_cases hy : y.val < P
  · rw [if_pos hx,if_pos hy] at h1
    have h2 : x.val*w ≡ y.val*w [MOD P] := Nat.ModEq.add_right_cancel' s h1
    have h3 := Nat.ModEq.cancel_right_of_coprime hc h2
    rwa [Nat.ModEq,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h3
  · rw [if_pos hx,if_neg hy] at h1
    have := Nat.mod_lt (x.val*w+s) (show 0 < P by omega); omega
  · rw [if_neg hx,if_pos hy] at h1
    have := Nat.mod_lt (y.val*w+s) (show 0 < P by omega); omega
  · rwa [if_neg hx,if_neg hy] at h1

def filler (hPu : P ≤ u) (hc : P.Coprime (R*b)) (t : Fin R × Fin b) : Perm (Fin u) :=
  Equiv.ofBijective (cyclic hPu (R*b) (finProdFinEquiv t).val)
    (Finite.injective_iff_bijective.mp (cyclic_injective hPu hc _))

/-- A filler is among the first j places of at most jRb/P+1 lists. -/
theorem filler_count [NeZero b] (hb : b ≤ u) (hPu : P ≤ u) (hbP : b ≤ P) (hc : P.Coprime (R*b))
    (f : Fin u) (o : Bool) (j : Fin b) :
    ((univ.filter fun t => num ((flip hb o).symm (.inr ((filler hPu hc t).symm f) : Slot g b u)) <
      j.val).card:ℝ) ≤ (j.val*(R*b):ℝ)/P+1 := by
  have hj := j.isLt
  have hP : 0 < P := by omega
  set w := R*b with hw
  let A : ℕ := if o then (b-j.val)*w else 0
  have hnum (x : Fin u) (h : num ((flip hb o).symm (.inr x : Slot g b u)) < j.val) :
      x.val < b ∧ A ≤ x.val*w ∧ x.val*w+w ≤ A+j.val*w := by
    cases o
    · have h1 : x.val < j.val := by
        have : num ((flip hb false).symm (.inr x : Slot g b u)) = x.val := num_filler x
        omega
      refine ⟨by omega,Nat.zero_le _,?_⟩
      have := Nat.mul_le_mul_right w (show x.val+1 ≤ j.val by omega)
      change _ ≤ 0+_
      linarith
    · have h1 : num ((flip hb true).symm (.inr x : Slot g b u)) =
          if x.val < b then b-1-x.val else x.val := num_back hb x
      rw [h1] at h
      split at h
      · rename_i h2
        refine ⟨h2,Nat.mul_le_mul_right w (show b-j.val ≤ x.val by omega),?_⟩
        have h3 := Nat.mul_le_mul_right w (show x.val+1 ≤ b-j.val+j.val by omega)
        change _ ≤ (b-j.val)*w+_
        linarith
      · omega
  have h1 := residue_count hP A (j.val*w) f.val
  have h2 : (univ.filter fun t => num ((flip hb o).symm (.inr ((filler hPu hc t).symm f) : Slot g b u)) <
      j.val).card ≤ ((Ico A (A+j.val*w)).filter fun n => n % P = f.val % P).card := by
    refine card_le_card_of_injOn
      (fun t => ((filler hPu hc t).symm f).val*w+(finProdFinEquiv t).val) (fun t ht => ?_) ?_
    · obtain ⟨h3,h4,h5⟩ := hnum _ (mem_filter.mp ht).2
      have h6 := (finProdFinEquiv t).isLt
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp only; omega,by dsimp only; omega⟩,?_⟩)
      have h7 : f = filler hPu hc t ((filler hPu hc t).symm f) := by simp
      have h8 := congrArg Fin.val h7
      change _ = (cyclic hPu (R*b) _ _).val at h8
      rw [cyclic_val,if_pos (by omega)] at h8
      dsimp only
      rw [h8,Nat.mod_mod]
    · intro t _ t' _ h
      have h6 := (finProdFinEquiv t).isLt
      have h7 := (finProdFinEquiv t').isLt
      have h8 := congrArg (· % w) h
      simp only [Nat.mul_add_mod_self_right] at h8
      rw [Nat.mod_eq_of_lt h6,Nat.mod_eq_of_lt h7] at h8
      exact finProdFinEquiv.injective (Fin.ext h8)
  refine (Nat.cast_le.mpr h2).trans (h1.trans (le_of_eq ?_))
  rw [hw]; push_cast; ring

/-- The finite lower bound. The construction is repeated q times and rest voters are added. -/
theorem size_bound (hg : 0 < g) (h0 : 0 < b) (hb : b ≤ u) (hPu : P ≤ u) (hbP : b ≤ P)
    (hc : P.Coprime (R*b)) {W F : ℝ} {q rest : ℕ}
    (h1 : 2*R*harm b+(g*b)*(2*(R*b)/u) ≤ W)
    (h2 : 2*g*∑ j : Fin b, ((j.val*(R*b):ℝ)/P+1)/((j.val:ℝ)+1)+(g*b)*(2*(R*b)*g/u) ≤ W)
    (hF : F ∈ sizedFactors (tableStats (u+g*b) 1 ∪ pairStats (u+g*b)) (q*(R*b*(2*(g+1)))+rest)) :
    (g*b)*(q*(2*R*harm b)) ≤ F*(q*W+(g*b)*(rest/(u+g*b:ℕ))) := by
  have : NeZero b := ⟨h0.ne'⟩
  have : Nonempty (Fin g × Fin b) := ⟨⟨⟨0,hg⟩,⟨0,h0⟩⟩⟩
  let φ := filler (R:=R) (b:=b) hPu hc
  let J := (Fin q × Main R g b) ⊕ Fin rest
  let V (a : Fin g × Fin b) : J → Ballot (u+g*b)
    | .inl v => vote (moved hb φ a v.2)
    | .inr _ => Equiv.refl _
  let w (a : Fin g × Fin b) : J → Fin (u+g*b) → ℝ
    | .inl v => even (cut (u:=u) a v.2) (vote (moved hb φ a v.2))
    | .inr _ => even (u+g*b) (Equiv.refl _)
  have hrest (c : Fin (u+g*b)) : even (u+g*b) (Equiv.refl _) c = 1/((u+g*b:ℕ):ℝ) := if_pos c.isLt
  have hsum (a : Fin g × Fin b) (c : Slot g b u) : ∑ j, w a j (place g b u c) =
      q*∑ v, pay hb φ a v c+rest/(u+g*b:ℕ) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    refine congrArg₂ (·+·) ?_ ?_
    · change ∑ _i : Fin q, ∑ v, even (cut (u:=u) a v) (vote (moved hb φ a v)) (place g b u c) = _
      simp only [pay_even]
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    · change ∑ _i : Fin rest, even (u+g*b) (Equiv.refl _) (place g b u c) = _
      simp only [hrest]
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one_div]
  have hcol (c : Slot g b u) : ∑ a : Fin g × Fin b, ∑ v, pay hb φ a v c ≤ W := by
    rcases c with c | f
    · exact (active_column hb φ c).trans h1
    · exact (filler_column hb φ (C:=fun j => (j*(R*b):ℝ)/P+1)
        (fun f o j => filler_count hb hPu hbP hc f o j) f).trans h2
  have key := sized_columns (Θ:=Fin g × Fin b) (J:=J) (P:=V) (u:=w) (z:=fun _ => 1)
    (W:=q*W+(g*b)*(rest/(u+g*b:ℕ))) (by
      simp only [J,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
        Fintype.card_option]) (fun a j => by
      rcases j with v | i
      · exact even_agrees (cut_pos hb a v.2) ((cut_le hb a v.2).trans (Nat.le_add_right _ _)) _
      · exact even_agrees (by omega) le_rfl _) (fun κ hκ a a' => by
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
      refine congrArg₂ (·+·) (sum_congr rfl fun i _ => ?_) rfl
      exact (moved_same hb φ a hκ).trans (moved_same hb φ a' hκ).symm)
    (fun a => place g b u (.inl a)) (fun _ => zero_le_one) (fun c => by
      obtain ⟨c,rfl⟩ := (place g b u).surjective c
      simp only [one_mul,hsum]
      rw [sum_add_distrib,← mul_sum]
      refine add_le_add (mul_le_mul_of_nonneg_left (hcol c) (Nat.cast_nonneg _)) (le_of_eq ?_)
      simp) hF
  refine le_trans ?_ key
  simp only [one_mul,hsum]
  calc _ = ∑ _a : Fin g × Fin b, (q:ℝ)*(2*R*harm b) := by simp
    _ ≤ _ := sum_le_sum fun a _ => le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_left (own_pay hb φ a) (Nat.cast_nonneg _)) (by positivity)

#print axioms JointRanks.Size.size_bound
end JointRanks.Size
