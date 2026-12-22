import RankingBound
import RationalLaw

/-! Welfare guarantees on an electorate whose voters follow any rational law.
The first r positions of a ballot hold one member of each of r groups, and the
rivals may have unequal weights inside a group. -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real JointRanks.Reading
variable {r f m : ℕ} {k : Fin r → ℕ}

/-- Weight per unit of utility from place i on, along the ballot of g. -/
def along (x : (Σ i, Fin (k i)) → ℝ) (i : ℕ) (g : Voter k) : ℝ :=
  ∑ j : Fin r, if i ≤ j.val then x ⟨j,g j⟩/((j.val:ℝ)+1) else 0

/-- Weighted utility of one name on the ballot of g, summed over the rivals. -/
def column (x : (Σ i, Fin (k i)) → ℝ) (g : Voter k) (c : Name k f) : ℝ :=
  ∑ a : Σ i, Fin (k i), x a * rivalWorth a g c

variable {x : (Σ i, Fin (k i)) → ℝ}

theorem rival_split (f : ℕ) (a : Σ i, Fin (k i)) (g : Voter k) (c : Name k f) :
    rivalWorth a g c ≤ (if g a.1 = a.2 then (if key g c ≤ a.1.val then 1/((a.1.val:ℝ)+1) else 0)
      else 0) + if key g c ≤ r then 1/((r+f:ℕ):ℝ) else 0 := by
  have h0 : (0:ℝ) ≤ 1/((r+f:ℕ):ℝ) := by positivity
  unfold rivalWorth worth size
  by_cases ha : g a.1 = a.2
  · simp only [ha,if_true,a.1.isLt]
    have : (0:ℝ) ≤ if key g c ≤ r then 1/((r+f:ℕ):ℝ) else 0 := by split <;> [exact h0; exact le_rfl]
    push_cast at this ⊢
    linarith
  · simp only [ha,if_false,lt_irrefl,zero_add]
    exact le_rfl

theorem chosen_sum (g : Voter k) (F : Fin r → ℝ) :
    ∑ a : Σ i, Fin (k i), x a * (if g a.1 = a.2 then F a.1 else 0) = ∑ i, x ⟨i,g i⟩ * F i := by
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  simp

theorem column_split (hx : ∀ a, 0 ≤ x a) (g : Voter k) (c : Name k f) :
    column x g c ≤ (∑ i, x ⟨i,g i⟩ * if key g c ≤ i.val then 1/((i.val:ℝ)+1) else 0) +
      if key g c ≤ r then (∑ a, x a)/((r+f:ℕ):ℝ) else 0 := by
  unfold column
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (rival_split f a g c) (hx a)).trans_eq ?_
  simp only [mul_add,sum_add_distrib]
  rw [chosen_sum g fun i => if key g c ≤ i.val then 1/((i.val:ℝ)+1) else 0,← sum_mul]
  split <;> ring

theorem column_group (hx : ∀ a, 0 ≤ x a) (g : Voter k) (i : Fin r) (c : Fin (k i)) :
    column (f:=f) x g (.inl ⟨i,c⟩) ≤
      if g i = c then along x i.val g + (∑ a, x a)/((r+f:ℕ):ℝ) else 0 := by
  refine (column_split hx g _).trans ?_
  by_cases h : g i = c
  · have hk : key (f:=f) g (.inl ⟨i,c⟩) = i.val := by simp [key,h]
    rw [if_pos h,hk,if_pos i.isLt.le]
    refine le_of_eq (congrArg (· + _) (sum_congr rfl fun j _ => ?_))
    split <;> ring
  · have hk : key (f:=f) g (.inl ⟨i,c⟩) = r+1 := by simp [key,h]
    rw [if_neg h,hk,if_neg (by omega),add_zero]
    refine le_of_eq (sum_eq_zero fun j _ => ?_)
    rw [if_neg (by have := j.isLt; omega),mul_zero]

theorem column_filler (hx : ∀ a, 0 ≤ x a) (g : Voter k) (c : Fin f) :
    column (k:=k) x g (.inr c) ≤ (∑ a, x a)/((r+f:ℕ):ℝ) := by
  refine (column_split hx g _).trans ?_
  change (∑ i : Fin r, x ⟨i,g i⟩ * if r ≤ i.val then 1/((i.val:ℝ)+1) else 0) +
    (if r ≤ r then (∑ a, x a)/((r+f:ℕ):ℝ) else 0) ≤ _
  rw [if_pos le_rfl,sum_eq_zero fun i _ => by rw [if_neg (by have := i.isLt; omega),mul_zero],zero_add]

theorem own_sum (x : (Σ i, Fin (k i)) → ℝ) (g : Voter k) :
    ∑ a : Σ i, Fin (k i), x a * rivalWorth (f:=f) a g (.inl a) = along x 0 g := by
  have h1 (a : Σ i, Fin (k i)) : rivalWorth (f:=f) a g (.inl a) =
      if g a.1 = a.2 then 1/((a.1.val:ℝ)+1) else 0 := by
    unfold rivalWorth worth key size
    by_cases h : g a.1 = a.2
    · simp [h]
    · simp [h]
  simp only [h1]
  rw [chosen_sum g fun i => 1/((i.val:ℝ)+1)]
  refine sum_congr rfl fun i _ => ?_
  rw [if_pos (Nat.zero_le _)]; ring

/-- Chance that the rule elects a name when T voters follow the law w. -/
def elects {T : ℕ} {limit : Asked T m → Prop} (e : Name k f ≃ Fin m) {A : Type} [Fintype A]
    (β : A → Voter k) (w : A → ℝ) (ρ : Rule T m limit) (c : Name k f) : ℝ :=
  sampled (T:=T) w fun y => ρ.output (fun j => ranking e (β (y j))) (e c)

section
variable {T : ℕ} {limit : Asked T m → Prop} {e : Name k f ≃ Fin m} {A : Type} [Fintype A]
  {β : A → Voter k} {w : A → ℝ}

theorem elects_nonneg (hw : ∀ v, 0 ≤ w v) (ρ : Rule T m limit) (c : Name k f) :
    0 ≤ elects e β w ρ c := sampled_nonneg hw fun _ => (ρ.output_lottery _).1 _

theorem elects_total (hw : ∑ v, w v = 1) (ρ : Rule T m limit) : ∑ c, elects e β w ρ c = 1 := by
  unfold elects
  rw [← sampled_sum]
  simp only [e.sum_comp,(ρ.output_lottery _).2]
  exact sampled_const hw 1

/-- One guarantee, weighted over all rivals. -/
theorem law_bound [DecidableEq A] (hf : 0 < f) {n : ℕ} {φ : Fin n → A} (hφ : Realizes φ w)
    {ρ : Rule T m limit} {F : ℝ} (hρ : guarantees n ρ F) (hx : ∀ a, 0 ≤ x a) :
    ∑ v, w v * along x 0 (β v) ≤ F * ∑ c, elects e β w ρ c * ∑ v, w v * column x (β v) c := by
  let P : Fin n → Ballot m := fun i => ranking e (β (φ i))
  let u (a : Σ i, Fin (k i)) (i : Fin n) (c : Fin m) : ℝ := rivalWorth a (β (φ i)) (e.symm c)
  have hu (a) (i) : agrees (P i) (u a i) :=
    worth_agrees e hf (by split; exacts [a.1.isLt.le,le_rfl]) _
  have hwel (a c) : welfare (u a) c = ∑ v, w v * rivalWorth a (β v) (e.symm c) := by
    rw [← hφ.mean fun v => rivalWorth a (β v) (e.symm c),← mul_sum]
    unfold welfare
    ring
  have hearn (a) : Reading.earned ρ P (u a) =
      ∑ c, elects e β w ρ c * ∑ v, w v * rivalWorth a (β v) c := by
    unfold Reading.earned
    refine (hφ.sampled (T:=T) fun y =>
      ∑ c, ρ.output (fun j => ranking e (β (y j))) c * welfare (u a) c).trans ?_
    rw [sampled_sum,← e.sum_comp]
    refine sum_congr rfl fun c _ => ?_
    rw [hwel,e.symm_apply_apply,mul_comm,elects,← sampled_mul]
    exact congrArg _ (funext fun y => mul_comm _ _)
  calc _ = ∑ a, x a * welfare (u a) (e (.inl a)) := by
        simp only [hwel,e.symm_apply_apply,← own_sum (f:=f) x,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => by ring
    _ ≤ ∑ a, x a * (F * ∑ c, elects e β w ρ c * ∑ v, w v * rivalWorth a (β v) c) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
          ((hρ P (u a) (hu a) _).trans_eq (by rw [hearn])) (hx a)
    _ = _ := by
        simp only [column,mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun v _ => by ring

end
#print axioms JointRanks.Rankings.law_bound
#print axioms JointRanks.Rankings.column_group
end JointRanks.Rankings
