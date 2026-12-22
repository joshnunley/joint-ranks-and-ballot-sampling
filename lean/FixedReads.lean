import Reading

/-! Procedures whose questions are all chosen before the first answer, and
random mixtures of procedures. Masses of a mixture add up as in the paper:
if the weighted earnings of several rules cover the welfare of every
candidate, their mixture has a ratio guarantee equal to the total mass. -/
noncomputable section
namespace JointRanks.Reading
open Finset
variable {T m : ℕ} {limit : Asked T m → Prop}

def script (F : (Fin T → Fin m → Fin m) → Fin m → ℝ) :
    List (Fin T × Fin m) → (Fin T → Fin m → Fin m) → Tree T m
  | [], g => .stop (F g)
  | e :: l, g => .ask e.1 e.2 fun c =>
      script F l (Function.update g e.1 (Function.update (g e.1) e.2 c))

theorem script_run (F : (Fin T → Fin m → Fin m) → Fin m → ℝ) (l : List (Fin T × Fin m))
    (g : Fin T → Fin m → Fin m) (x : Fin T → Ballot m) :
    (script F l g).run x = F fun j r => if (j,r) ∈ l then x j r else g j r := by
  induction l generalizing g with
  | nil => simp [script,Tree.run]
  | cons e l ih =>
    rw [script,Tree.run,ih]
    congr 1
    funext j r
    by_cases h : (j,r) ∈ l
    · simp [h]
    by_cases hj : j = e.1
    · subst hj
      by_cases hr : r = e.2
      · subst hr; simp
      · have : (e.1,r) ≠ e := fun he => hr (congrArg Prod.snd he)
        simp [h,hr,this]
    · have : (j,r) ≠ e := fun he => hj (congrArg Prod.fst he)
      simp [h,hj,this]

theorem script_fixed (F : (Fin T → Fin m → Fin m) → Fin m → ℝ) (l : List (Fin T × Fin m))
    (g : Fin T → Fin m → Fin m) : (script F l g).fixed l := by
  induction l generalizing g with
  | nil => rfl
  | cons e l ih => exact ⟨l,rfl,fun _ => ih _⟩

theorem script_legal (F : (Fin T → Fin m → Fin m) → Fin m → ℝ) (hF : ∀ g, lottery (F g))
    (l : List (Fin T × Fin m)) (g : Fin T → Fin m → Fin m) (S : Asked T m)
    (h : limit fun j => S j ∪ univ.filter fun r => (j,r) ∈ l) :
    (script F l g).legal limit S := by
  induction l generalizing g S with
  | nil => exact ⟨by simpa using h,hF g⟩
  | cons e l ih =>
    intro c
    apply ih
    convert h using 1
    funext j
    ext r
    by_cases hj : j = e.1
    · subst hj
      have : (e.1,r) = e ↔ r = e.2 := by
        rw [Prod.ext_iff]; simp
      simp [this]
      tauto
    · have : (j,r) ≠ e := fun he => hj (congrArg Prod.fst he)
      simp [hj,this]

/-- Any output depending only on the requested entries comes from a tree. -/
theorem fixed_tree (R : Asked T m) (hR : limit R) (f : (Fin T → Ballot m) → Fin m → ℝ)
    (hf : ∀ x, lottery (f x)) (hd : ∀ x y, (∀ j, ∀ r ∈ R j, x j r = y j r) → f x = f y) :
    ∃ t : Tree T m, t.legal limit (fun _ => ∅) ∧ (∃ l, t.fixed l) ∧ ∀ x, t.run x = f x := by
  classical
  let F (g : Fin T → Fin m → Fin m) : Fin m → ℝ :=
    if h : ∃ x : Fin T → Ballot m, ∀ j, ∀ r ∈ R j, x j r = g j r then f h.choose else f fun _ => 1
  have hF (g) : lottery (F g) := by
    unfold F
    split
    · exact hf _
    · exact hf _
  let l := (univ.filter fun e : Fin T × Fin m => e.2 ∈ R e.1).toList
  have hl (j : Fin T) (r : Fin m) : (j,r) ∈ l ↔ r ∈ R j := by simp [l]
  refine ⟨script F l fun _ r => r,script_legal F hF l _ _ ?_,⟨l,script_fixed F l _⟩,fun x => ?_⟩
  · convert hR using 1
    funext j
    ext r
    simp [hl]
  · rw [script_run]
    have he : ∃ y : Fin T → Ballot m, ∀ j, ∀ r ∈ R j,
        y j r = (fun j r => if (j,r) ∈ l then x j r else r) j r :=
      ⟨x,fun j r hr => by simp [hl,hr]⟩
    unfold F
    rw [dif_pos he]
    refine hd _ _ fun j r hr => (he.choose_spec j r hr).trans ?_
    simp [hl,hr]

/-- A random choice between procedures with fixed questions. -/
theorem fixed_rule {I : Type} [Fintype I] (v : I → ℝ) (hv : ∀ i, 0 ≤ v i) (hs : ∑ i, v i = 1)
    (R : I → Asked T m) (hR : ∀ i, limit (R i))
    (f : I → (Fin T → Ballot m) → Fin m → ℝ) (hf : ∀ i x, lottery (f i x))
    (hd : ∀ i x y, (∀ j, ∀ r ∈ R i j, x j r = y j r) → f i x = f i y) :
    ∃ r : Rule T m limit, r.Early ∧ ∀ x c, r.output x c = ∑ i, v i * f i x c := by
  choose t ht he hr using fun i => fixed_tree (R i) (hR i) (f i) (hf i) (hd i)
  exact ⟨⟨I,inferInstance,v,hv,hs,t,ht⟩,he,fun x c =>
    sum_congr rfl fun i _ => by rw [hr]⟩

/-- Choose a rule at random in proportion to its mass. -/
def mixture {I : Type} [Fintype I] (D : I → ℝ) (hD : ∀ i, 0 ≤ D i) (hs : 0 < ∑ i, D i)
    (r : I → Rule T m limit) : Rule T m limit where
  Seed := Σ i, (r i).Seed
  finite := inferInstance
  weight s := D s.1 / (∑ i, D i) * (r s.1).weight s.2
  nonneg s := mul_nonneg (div_nonneg (hD _) hs.le) ((r s.1).nonneg s.2)
  total := by
    rw [Fintype.sum_sigma]
    simp only [← mul_sum,(r _).total,mul_one,← sum_div]
    exact div_self hs.ne'
  tree s := (r s.1).tree s.2
  legal s := (r s.1).legal s.2

theorem mixture_early {I : Type} [Fintype I] {D : I → ℝ} (hD : ∀ i, 0 ≤ D i)
    (hs : 0 < ∑ i, D i) {r : I → Rule T m limit} (h : ∀ i, (r i).Early) :
    (mixture D hD hs r).Early := fun s => h s.1 s.2

theorem mixture_output {I : Type} [Fintype I] {D : I → ℝ} (hD : ∀ i, 0 ≤ D i)
    (hs : 0 < ∑ i, D i) (r : I → Rule T m limit) (x : Fin T → Ballot m) (c : Fin m) :
    (mixture D hD hs r).output x c = ∑ i, D i / (∑ i, D i) * (r i).output x c := by
  change (∑ s : (Σ i, (r i).Seed), D s.1 / (∑ i, D i) * (r s.1).weight s.2 *
    ((r s.1).tree s.2).run x c) = _
  rw [Fintype.sum_sigma]
  unfold Rule.output
  simp only [mul_sum,mul_assoc]

theorem mixture_earned {I : Type} [Fintype I] {D : I → ℝ} (hD : ∀ i, 0 ≤ D i)
    (hs : 0 < ∑ i, D i) (r : I → Rule T m limit) {n : ℕ} (P : Fin n → Ballot m)
    (u : Fin n → Fin m → ℝ) :
    (∑ i, D i) * earned (mixture D hD hs r) P u = ∑ i, D i * earned (r i) P u := by
  unfold earned
  simp only [mixture_output,sum_mul]
  have h (x : Fin T → Fin n) : (∑ c, ∑ i, D i / (∑ i, D i) * (r i).output (P ∘ x) c * welfare u c) =
      ∑ i, D i / (∑ i, D i) * ∑ c, (r i).output (P ∘ x) c * welfare u c := by
    rw [sum_comm]
    simp only [mul_sum,mul_assoc]
  simp only [h]
  rw [sampled_sum univ (fun i x => D i / (∑ i, D i) * ∑ c, (r i).output (P ∘ x) c * welfare u c)]
  simp only [sampled_mul]
  rw [← sum_mul,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,mul_div_cancel₀ _ hs.ne']

/-- Covering every candidate by weighted earnings gives a guarantee. -/
theorem cover {I : Type} [Fintype I] {D : I → ℝ} (hD : ∀ i, 0 ≤ D i) (hs : 0 < ∑ i, D i)
    (r : I → Rule T m limit) {n : ℕ}
    (h : ∀ P : Fin n → Ballot m, ∀ u : Fin n → Fin m → ℝ, (∀ i, agrees (P i) (u i)) →
      ∀ a, welfare u a ≤ ∑ i, D i * earned (r i) P u) :
    guarantees n (mixture D hD hs r) (∑ i, D i) := fun P u hu a =>
  (h P u hu a).trans_eq (mixture_earned hD hs r P u).symm

theorem earned_nonneg {n : ℕ} (r : Rule T m limit) {P : Fin n → Ballot m}
    {u : Fin n → Fin m → ℝ} (hu : ∀ i, agrees (P i) (u i)) : 0 ≤ earned r P u :=
  sampled_nonneg (fun _ => by positivity) fun x => sum_nonneg fun c _ =>
    mul_nonneg ((r.output_lottery _).1 c) (welfare_nonneg hu c)

#print axioms JointRanks.Reading.fixed_tree
#print axioms JointRanks.Reading.fixed_rule
#print axioms JointRanks.Reading.cover
end JointRanks.Reading
