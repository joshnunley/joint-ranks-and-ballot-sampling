import DataCost

/-! Exchanging a name between two ballots. The places are the first u and then g groups of b.
A second pair of ballots with every group reversed restores all head-to-head totals. -/
noncomputable section
namespace JointRanks.Size
open Finset Equiv JointRanks.Reading
variable {g b u : ℕ}

/-- Active names in g groups and u fillers. The same type labels the places: the first u and
then the groups in order. -/
abbrev Slot (g b u : ℕ) := (Fin g × Fin b) ⊕ Fin u

def place (g b u : ℕ) : Slot g b u ≃ Fin (u+g*b) :=
  (Equiv.sumComm _ _).trans ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv)

def num (x : Slot g b u) : ℕ := (place g b u x).val

theorem num_active (h : Fin g) (i : Fin b) : num (.inl (h,i) : Slot g b u) = u+(i.val+b*h.val) := by
  simp [num,place]

theorem num_filler (f : Fin u) : num (.inr f : Slot g b u) = f.val := by simp [num,place]

theorem num_injective : Function.Injective (num : Slot g b u → ℕ) := fun _ _ h =>
  (place g b u).injective (Fin.ext h)

variable (hb : b ≤ u)

/-- Reverse the first b places and every group. -/
def turnBack : Perm (Slot g b u) := Function.Involutive.toPerm
  (Sum.map (fun a => (a.1,a.2.rev)) fun f => if h : f.val < b then ⟨b-1-f.val,by omega⟩ else f) (by
    rintro (⟨h,i⟩ | f)
    · simp
    · simp only [Sum.map_inr]
      congr 1
      by_cases h : f.val < b
      · rw [dif_pos h,dif_pos (show b-1-f.val < b by omega)]
        ext; dsimp only; omega
      · rw [dif_neg h,dif_neg h])

theorem back_active (h : Fin g) (i : Fin b) : turnBack hb (.inl (h,i)) = .inl (h,i.rev) := rfl

theorem back_filler (f : Fin u) : turnBack hb (.inr f : Slot g b u) =
    .inr (if h : f.val < b then ⟨b-1-f.val,by omega⟩ else f) := rfl

theorem num_back (f : Fin u) : num (turnBack hb (.inr f : Slot g b u)) = if f.val < b then b-1-f.val else f.val := by
  rw [back_filler,num_filler]
  split <;> rfl

/-- Exchange the first b places with group h. -/
def link (h : Fin g) : Perm (Slot g b u) := Function.Involutive.toPerm
  (fun x => match x with
    | .inl a => if a.1 = h then .inr (Fin.castLE hb a.2) else .inl a
    | .inr f => if hf : f.val < b then .inl (h,⟨f.val,hf⟩) else .inr f) (by
    rintro (⟨h',i⟩ | f)
    · by_cases hh : h' = h
      · subst hh; simp
      · simp [hh]
    · by_cases hf : f.val < b
      · simp [hf]
      · simp [hf])

theorem link_own (h : Fin g) (i : Fin b) : link hb h (.inl (h,i)) = .inr (Fin.castLE hb i) := if_pos rfl

theorem link_active {h h' : Fin g} (hh : h' ≠ h) (i : Fin b) : link hb h (.inl (h',i)) = .inl (h',i) :=
  if_neg hh

theorem link_top (h : Fin g) (i : Fin b) : link hb h (.inr (Fin.castLE hb i)) = .inl (h,i) :=
  dif_pos i.isLt

theorem link_low (h : Fin g) {f : Fin u} (hf : ¬ f.val < b) : link hb h (.inr f) = .inr f := dif_neg hf

/-- Exchange one place of the first b with the same place of group h. -/
def cross (a : Fin g × Fin b) : Perm (Slot g b u) := swap (.inr (Fin.castLE hb a.2)) (.inl a)

theorem cross_own (a : Fin g × Fin b) : cross hb a (.inl a) = .inr (Fin.castLE hb a.2) :=
  swap_apply_right _ _

theorem cross_top (a : Fin g × Fin b) : cross hb a (.inr (Fin.castLE hb a.2)) = .inl a :=
  swap_apply_left _ _

theorem cross_active {a c : Fin g × Fin b} (h : c ≠ a) : cross hb a (.inl c) = .inl c :=
  swap_apply_of_ne_of_ne (by simp) (by simpa using h)

theorem cross_filler {a : Fin g × Fin b} {f : Fin u} (h : f ≠ Fin.castLE hb a.2) :
    cross hb a (.inr f) = .inr f := swap_apply_of_ne_of_ne (by simpa using h) (by simp)

theorem cross_other {a : Fin g × Fin b} {x : Slot g b u} (h1 : x ≠ .inr (Fin.castLE hb a.2))
    (h2 : x ≠ .inl a) : cross hb a x = x := swap_apply_of_ne_of_ne h1 h2

/-- Two ballots with one exchange keep each count of a name at a place. -/
theorem exchange_one (a : Fin g × Fin b) (f : Slot g b u → ℤ) (y : Slot g b u) :
    f (cross hb a y)+f (cross hb a (link hb a.1 y)) = f y+f (link hb a.1 y) := by
  obtain ⟨h,i⟩ := a
  by_cases h1 : y = .inr (Fin.castLE hb i)
  · subst h1
    rw [link_top,cross_top hb (h,i),cross_own hb (h,i)]; ring
  by_cases h2 : y = .inl (h,i)
  · subst h2
    rw [link_own,cross_top hb (h,i),cross_own hb (h,i)]; ring
  have h3 : link hb h y ≠ .inr (Fin.castLE hb i) := fun e => h2 (by
    rw [← link_own hb h i] at e; exact (link hb h).injective e)
  have h4 : link hb h y ≠ .inl (h,i) := fun e => h1 (by
    rw [← link_top hb h i] at e; exact (link hb h).injective e)
  rw [cross_other hb h1 h2,cross_other hb h3 h4]

/-- Comparisons on a ballot and on the ballot with all groups reversed. -/
def above (x y : Slot g b u) : ℤ :=
  (if num x < num y then 1 else 0)+if num (turnBack hb x) < num (turnBack hb y) then 1 else 0

theorem above_top {i j : Fin b} (h : i ≠ j) :
    above hb (.inr (Fin.castLE hb i) : Slot g b u) (.inr (Fin.castLE hb j)) = 1 := by
  have h1 : i.val ≠ j.val := fun e => h (Fin.ext e)
  have := i.isLt; have := j.isLt
  unfold above
  rw [num_back,num_back,num_filler,num_filler]
  simp only [Fin.val_castLE,i.isLt,j.isLt,if_true]
  split_ifs <;> omega

theorem above_group {h : Fin g} {i j : Fin b} (hij : i ≠ j) :
    above hb (.inl (h,i) : Slot g b u) (.inl (h,j)) = 1 := by
  have h1 : i.val ≠ j.val := fun e => hij (Fin.ext e)
  have := i.isLt; have := j.isLt
  unfold above
  rw [back_active,back_active]
  simp only [num_active,Fin.val_rev]
  split_ifs <;> omega

theorem above_low (h : Fin g) (i j : Fin b) :
    above hb (.inr (Fin.castLE hb i) : Slot g b u) (.inl (h,j)) = 2 := by
  have := i.isLt; have := j.isLt
  unfold above
  rw [back_active,num_back,num_filler]
  simp only [num_active,Fin.val_rev,Fin.val_castLE,i.isLt,if_true]
  rw [if_pos (by omega),if_pos (by omega)]; rfl

theorem above_high (h : Fin g) (i j : Fin b) :
    above hb (.inl (h,j) : Slot g b u) (.inr (Fin.castLE hb i)) = 0 := by
  have := i.isLt; have := j.isLt
  unfold above
  rw [back_active,num_back,num_filler]
  simp only [num_active,Fin.val_rev,Fin.val_castLE,i.isLt,if_true]
  rw [if_neg (by omega),if_neg (by omega)]; rfl

/-- The comparisons with one other place. -/
theorem above_exchange (h : Fin g) (i : Fin b) {z : Slot g b u} (h1 : z ≠ .inr (Fin.castLE hb i))
    (h2 : z ≠ .inl (h,i)) :
    above hb (.inr (Fin.castLE hb i)) z+above hb (.inl (h,i)) (link hb h z) =
      above hb (.inl (h,i)) z+above hb (.inr (Fin.castLE hb i)) (link hb h z) ∧
    above hb z (.inr (Fin.castLE hb i))+above hb (link hb h z) (.inl (h,i)) =
      above hb z (.inl (h,i))+above hb (link hb h z) (.inr (Fin.castLE hb i)) := by
  rcases z with ⟨h',j⟩ | f
  · by_cases hh : h' = h
    · subst hh
      have hj : j ≠ i := fun e => h2 (by rw [e])
      rw [link_own,above_low,above_high,above_high,above_low,above_group hb hj,above_group hb hj.symm,
        above_top hb hj,above_top hb hj.symm]
      norm_num
    · rw [link_active hb hh]
      exact ⟨add_comm _ _,add_comm _ _⟩
  · by_cases hf : f.val < b
    · obtain ⟨j,rfl⟩ : ∃ j : Fin b, f = Fin.castLE hb j := ⟨⟨f.val,hf⟩,rfl⟩
      have hj : j ≠ i := fun e => h1 (by rw [e])
      rw [link_top,above_low,above_high,above_high,above_low,above_group hb hj,above_group hb hj.symm,
        above_top hb hj,above_top hb hj.symm]
      norm_num
    · rw [link_low hb h hf]
      exact ⟨add_comm _ _,add_comm _ _⟩

/-- The four ballots keep every head-to-head total. -/
theorem exchange_two (a : Fin g × Fin b) (y z : Slot g b u) :
    above hb (cross hb a y) (cross hb a z)+
      above hb (cross hb a (link hb a.1 y)) (cross hb a (link hb a.1 z)) =
    above hb y z+above hb (link hb a.1 y) (link hb a.1 z) := by
  obtain ⟨h,i⟩ := a
  have key (y : Slot g b u) : y = .inr (Fin.castLE hb i) ∨ y = .inl (h,i) ∨
      (y ≠ .inr (Fin.castLE hb i) ∧ y ≠ .inl (h,i) ∧ cross hb (h,i) y = y ∧
        cross hb (h,i) (link hb h y) = link hb h y) := by
    by_cases h1 : y = .inr (Fin.castLE hb i)
    · exact Or.inl h1
    by_cases h2 : y = .inl (h,i)
    · exact Or.inr (Or.inl h2)
    refine Or.inr (Or.inr ⟨h1,h2,cross_other hb h1 h2,cross_other hb (fun e => h2 ?_) fun e => h1 ?_⟩)
    · rw [← link_own hb h i] at e; exact (link hb h).injective e
    · rw [← link_top hb h i] at e; exact (link hb h).injective e
  have c1 := cross_top hb (h,i)
  have c2 := cross_own hb (h,i)
  dsimp only at c1 c2 ⊢
  rcases key y with rfl | rfl | ⟨y1,y2,y3,y4⟩ <;> rcases key z with rfl | rfl | ⟨z1,z2,z3,z4⟩
  · rw [link_top,c1,c2]; ring
  · rw [link_top,link_own,c1,c2]; ring
  · have := (above_exchange hb h i z1 z2).1
    rw [link_top,c1,c2,z3,z4]; linarith
  · rw [link_top,link_own,c1,c2]; ring
  · rw [link_own,c1,c2]; ring
  · have := (above_exchange hb h i z1 z2).1
    rw [link_own,c1,c2,z3,z4]; linarith
  · have := (above_exchange hb h i y1 y2).2
    rw [link_top,c1,c2,y3,y4]; linarith
  · have := (above_exchange hb h i y1 y2).2
    rw [link_own,c1,c2,y3,y4]; linarith
  · rw [y3,y4,z3,z4]

#print axioms JointRanks.Size.exchange_one
#print axioms JointRanks.Size.exchange_two
end JointRanks.Size
