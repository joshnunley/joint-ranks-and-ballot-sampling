import SizedCost
import Exchange
import RankWelfare

/-! The elections for tables of order one with head-to-head totals. Each possible rival is
moved to the first b places on some ballots. All counts stay the same. -/
noncomputable section
namespace JointRanks.Size
open Finset Equiv JointRanks.Reading
variable {g b u : ℕ}

/-- The ballot with name G x at place x. -/
def vote (G : Perm (Slot g b u)) : Ballot (u+g*b) := (place g b u).permCongr G

theorem vote_symm (G : Perm (Slot g b u)) (x : Slot g b u) :
    (vote G).symm (place g b u x) = place g b u (G.symm x) := by
  simp [vote,Equiv.permCongr_def]

/-- Utility split equally over the first k places. -/
def even {m : ℕ} (k : ℕ) (G : Ballot m) (c : Fin m) : ℝ := if (G.symm c).val < k then 1/(k:ℝ) else 0

theorem even_agrees {m k : ℕ} (h0 : 0 < k) (hk : k ≤ m) (G : Ballot m) : agrees G (even k G) := by
  refine ⟨fun c => by unfold even; split <;> positivity,?_,fun i j hij => ?_⟩
  · unfold even
    rw [← Equiv.sum_comp G]
    simp only [Equiv.symm_apply_apply]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have : (univ.filter fun i : Fin m => i.val < k).card = k := by
      rw [Fin.card_filter_val_lt,min_eq_right hk]
    rw [this,mul_one_div_cancel (Nat.cast_ne_zero.mpr h0.ne')]
  · unfold even
    simp only [Equiv.symm_apply_apply]
    split
    · rename_i h1
      rw [if_pos (lt_of_le_of_lt (Fin.le_def.mp hij) h1)]
    · split
      · positivity
      · exact le_rfl

theorem even_vote (k : ℕ) (G : Perm (Slot g b u)) (c : Slot g b u) :
    even k (vote G) (place g b u c) = if num (G.symm c) < k then 1/(k:ℝ) else 0 := by
  unfold even; rw [vote_symm]; rfl

variable (hb : b ≤ u)

/-- Reverse the groups or not. -/
def flip (o : Bool) : Perm (Slot g b u) := if o then turnBack hb else 1

theorem sum_flip (f : Slot g b u → ℤ) (x : Slot g b u) :
    ∑ o : Bool, f ((flip hb o).symm x) = f x+f (turnBack hb x) := by
  rw [Fintype.sum_bool,add_comm]; rfl

variable {R : ℕ} [NeZero b] (φ : Fin R × Fin b → Perm (Fin u))

/-- Names in the starting order of one round. -/
def round (t : Fin R × Fin b) : Perm (Slot g b u) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (Equiv.addRight t.2)) (φ t)

theorem round_active (t : Fin R × Fin b) (c : Fin g × Fin b) :
    (round φ t).symm (.inl c : Slot g b u) = .inl (c.1,c.2-t.2) := by
  rw [Equiv.symm_apply_eq]; simp [round]

theorem round_filler (t : Fin R × Fin b) (f : Fin u) :
    (round φ t).symm (.inr f : Slot g b u) = .inr ((φ t).symm f) := rfl

/-- Ballots of one round: one for the fillers and one per group, in both directions. -/
abbrev Main (R g b : ℕ) := (Fin R × Fin b) × Bool × Option (Fin g)

/-- The place in its group of the active name a in round t. -/
def spot (a : Fin g × Fin b) (t : Fin R × Fin b) : Fin g × Fin b := (a.1,a.2-t.2)

/-- The ballot before any exchange. -/
def plain (v : Main R g b) : Perm (Slot g b u) :=
  round φ v.1 * (match v.2.2 with | none => 1 | some h => link hb h) * flip hb v.2.1

/-- The ballot in the election with rival a. -/
def moved (a : Fin g × Fin b) (v : Main R g b) : Perm (Slot g b u) :=
  round φ v.1 * (match v.2.2 with
    | none => cross hb (spot a v.1)
    | some h => if h = a.1 then link hb h * cross hb (spot a v.1) else link hb h) * flip hb v.2.1

theorem moved_none (a : Fin g × Fin b) (t : Fin R × Fin b) (o : Bool) (c : Slot g b u) :
    (moved hb φ a (t,o,none)).symm c =
      (flip hb o).symm (cross hb (spot a t) ((round φ t).symm c)) := by
  simp only [moved,Perm.mul_def,Equiv.symm_trans_apply]
  congr 1

theorem moved_own (a : Fin g × Fin b) (t : Fin R × Fin b) (o : Bool) (c : Slot g b u) :
    (moved hb φ a (t,o,some a.1)).symm c =
      (flip hb o).symm (cross hb (spot a t) (link hb a.1 ((round φ t).symm c))) := by
  simp only [moved,if_true,Perm.mul_def,Equiv.symm_trans_apply]
  congr 1

theorem moved_other {a : Fin g × Fin b} {h : Fin g} (hh : h ≠ a.1) (t : Fin R × Fin b) (o : Bool)
    (c : Slot g b u) : (moved hb φ a (t,o,some h)).symm c =
      (flip hb o).symm (link hb h ((round φ t).symm c)) := by
  simp only [moved,if_neg hh,Perm.mul_def,Equiv.symm_trans_apply]
  congr 1

theorem plain_none (t : Fin R × Fin b) (o : Bool) (c : Slot g b u) :
    (plain hb φ (t,o,none) : Perm (Slot g b u)).symm c = (flip hb o).symm ((round φ t).symm c) := rfl

theorem plain_some (t : Fin R × Fin b) (o : Bool) (h : Fin g) (c : Slot g b u) :
    (plain hb φ (t,o,some h) : Perm (Slot g b u)).symm c =
      (flip hb o).symm (link hb h ((round φ t).symm c)) := rfl

/-- A statistic that the exchange keeps on every round. -/
theorem moved_sum (κ : Perm (Slot g b u) → ℤ) (a : Fin g × Fin b)
    (h : ∀ t : Fin R × Fin b, ∑ o, (κ (moved hb φ a (t,o,none))+κ (moved hb φ a (t,o,some a.1))) =
      ∑ o, (κ (plain hb φ (t,o,none))+κ (plain hb φ (t,o,some a.1)))) :
    ∑ v, κ (moved hb φ a v) = ∑ v, κ (plain hb φ v) := by
  have h1 (F : Main R g b → ℤ) : ∑ v, F v = ∑ t, (∑ o, (F (t,o,none)+F (t,o,some a.1)) +
      ∑ o, ∑ h ∈ univ.erase a.1, F (t,o,some h)) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun t _ => ?_
    rw [Fintype.sum_prod_type,← sum_add_distrib]
    refine sum_congr rfl fun o _ => ?_
    rw [Fintype.sum_option,← add_sum_erase _ _ (mem_univ a.1),add_assoc]
  rw [h1,h1]
  refine sum_congr rfl fun t _ => ?_
  rw [h t]
  congr 1
  refine sum_congr rfl fun o _ => sum_congr rfl fun h hh => congrArg κ ?_
  simp only [moved,plain,if_neg (ne_of_mem_erase hh)]

/-- All elections have the same position counts and head-to-head totals. -/
theorem moved_same (a : Fin g × Fin b) {κ : Ballot (u+g*b) → ℤ}
    (hκ : κ ∈ tableStats (u+g*b) 1 ∪ pairStats (u+g*b)) :
    ∑ v, κ (vote (moved hb φ a v)) = ∑ v, κ (vote (plain hb φ v)) := by
  refine moved_sum hb φ (fun G => κ (vote G)) a fun t => ?_
  rcases hκ with ⟨S,w,hS,rfl⟩ | ⟨c,c',rfl⟩
  · obtain ⟨c,rfl⟩ := card_eq_one.mp hS
    obtain ⟨c,rfl⟩ := (place g b u).surjective c
    simp only [mem_singleton,forall_eq,vote_symm,moved_none,moved_own,plain_none,plain_some]
    let f (x : Slot g b u) : ℤ := if place g b u x = w (place g b u c) then 1 else 0
    change ∑ o, (f _+f _) = ∑ o, (f _+f _)
    refine sum_congr rfl fun o _ => ?_
    exact exchange_one hb (spot a t) (fun x => f ((flip hb o).symm x)) ((round φ t).symm c)
  · obtain ⟨c,rfl⟩ := (place g b u).surjective c
    obtain ⟨c',rfl⟩ := (place g b u).surjective c'
    simp only [vote_symm,moved_none,moved_own,plain_none,plain_some,Fin.lt_def]
    rw [sum_add_distrib,sum_add_distrib]
    have h (x y : Slot g b u) : ∑ o : Bool,
        (if (place g b u ((flip hb o).symm x)).val < (place g b u ((flip hb o).symm y)).val
          then (1:ℤ) else 0) = above hb x y := by
      rw [Fintype.sum_bool,add_comm]; rfl
    rw [h,h,h,h]
    exact exchange_two hb (spot a t) _ _

#print axioms JointRanks.Size.even_agrees
#print axioms JointRanks.Size.moved_same
end JointRanks.Size
