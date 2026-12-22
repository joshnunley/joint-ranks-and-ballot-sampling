import Reading
import Value
import Mathlib.Data.Fin.Tuple.Sort

/-! A lower bound for rules that know every ranking exactly. The first r
positions of a ballot are filled from r separate groups, and every combination
of members occurs equally often. The rival is a member of one of the groups. -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real Equiv JointRanks.Reading
variable {r f : ℕ} {k : Fin r → ℕ}

/-- Members of the groups and other names. -/
abbrev Name (k : Fin r → ℕ) (f : ℕ) := (Σ i, Fin (k i)) ⊕ Fin f

/-- One member from every group. -/
abbrev Voter (k : Fin r → ℕ) := ∀ i, Fin (k i)

/-- Place in the ballot: chosen members first, then the other names, then the
members that were not chosen. -/
def key (g : Voter k) : Name k f → ℕ
  | .inl a => if g a.1 = a.2 then a.1.val else r+1
  | .inr _ => r

def size (r f j : ℕ) : ℕ := if j < r then j+1 else r+f

/-- Utility spread equally over the names whose place is at most j. -/
def worth (j : ℕ) (g : Voter k) (c : Name k f) : ℝ := if key g c ≤ j then 1/(size r f j:ℝ) else 0

theorem worth_total (hf : 0 < f) {j : ℕ} (hj : j ≤ r) (g : Voter k) :
    ∑ c : Name k f, worth j g c = 1 := by
  have h1 : ∑ c : Name k f, (if key g c ≤ j then (1:ℝ) else 0) = size r f j := by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    have h2 (i : Fin r) : ∑ c : Fin (k i), (if key (f:=f) g (.inl ⟨i,c⟩) ≤ j then (1:ℝ) else 0) =
        if i.val ≤ j then 1 else 0 := by
      have h3 (c : Fin (k i)) : (if key (f:=f) g (.inl ⟨i,c⟩) ≤ j then (1:ℝ) else 0) =
          if g i = c then (if i.val ≤ j then 1 else 0) else 0 := by
        unfold key
        by_cases h : g i = c
        · simp [h]
        · simp only [h,if_false]
          rw [if_neg (by omega)]
      simp only [h3]
      simp
    simp only [h2]
    unfold size
    by_cases h : j < r
    · rw [if_pos h]
      have h4 : ∀ c : Fin f, (if key (k:=k) g (.inr c) ≤ j then (1:ℝ) else 0) = 0 := fun c =>
        if_neg (not_le.mpr h)
      simp only [h4,sum_const_zero,add_zero]
      rw [sum_boole]
      have : (univ.filter fun i : Fin r => i.val ≤ j) = Iic ⟨j,h⟩ := by
        ext i; simp [Fin.le_def]
      rw [this,Fin.card_Iic]
    · have hjr : j = r := by omega
      subst hjr
      rw [if_neg h]
      have h4 : ∀ c : Fin f, (if key (k:=k) g (.inr c) ≤ j then (1:ℝ) else 0) = 1 := fun c =>
        if_pos le_rfl
      have h5 : ∀ i : Fin j, (if i.val ≤ j then (1:ℝ) else 0) = 1 := fun i => if_pos i.isLt.le
      simp only [h4,h5]
      simp
  have h0 : (size r f j:ℝ) ≠ 0 := by
    unfold size; split
    · exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
    · exact Nat.cast_ne_zero.mpr (by omega)
  have h6 (c : Name k f) : worth j g c = (if key g c ≤ j then (1:ℝ) else 0)/size r f j := by
    unfold worth; split <;> simp
  simp only [h6]
  rw [← sum_div,h1,div_self h0]

variable {m : ℕ} (e : Name k f ≃ Fin m)

/-- The ballot that sorts the names by their place. -/
def ranking (g : Voter k) : Ballot m := Tuple.sort fun c => key g (e.symm c)

theorem worth_agrees (hf : 0 < f) {j : ℕ} (hj : j ≤ r) (g : Voter k) :
    agrees (ranking e g) fun c => worth j g (e.symm c) := by
  refine ⟨fun c => by dsimp only [worth]; split <;> positivity,?_,fun a b hab => ?_⟩
  · rw [Equiv.sum_comp e.symm fun c => worth j g c]
    exact worth_total hf hj g
  · have h := Tuple.monotone_sort (fun c => key g (e.symm c)) hab
    simp only [Function.comp] at h
    dsimp only [worth,ranking]
    split
    · rename_i h1
      rw [if_pos (h.trans h1)]
    · split
      · positivity
      · exact le_rfl

/-- Utility in the election whose rival is a. -/
def rivalWorth (a : Σ i, Fin (k i)) (g : Voter k) : Name k f → ℝ :=
  worth (if g a.1 = a.2 then a.1.val else r) g

/-- Every rule faces the same electorate, so its lottery is the same. -/
theorem full_bound (hf : 0 < f) (hk : ∀ i, 0 < k i) (e : Name k f ≃ Fin m) {T : ℕ}
    {limit : Asked T m → Prop} (h0 : limit fun _ => ∅) {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) {W : ℝ}
    (hW0 : 0 < W)
    (hW : ∀ c : Name k f, (∑ g : Voter k, ∑ a : Σ i, Fin (k i), x a.1 * rivalWorth a g c) ≤
      W * Fintype.card (Voter k)) :
    ∑ i, x i/((i.val:ℝ)+1) ≤ distortion T m limit * W := by
  classical
  haveI : ∀ i, Nonempty (Fin (k i)) := fun i => ⟨⟨0,hk i⟩⟩
  have hm : 0 < m := by
    have : 0 < Fintype.card (Name k f) := Fintype.card_pos_iff.mpr ⟨.inr ⟨0,hf⟩⟩
    rwa [Fintype.card_congr e,Fintype.card_fin] at this
  set n := Fintype.card (Voter k)
  have hn : 0 < n := Fintype.card_pos
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let v : Fin n ≃ Voter k := (Fintype.equivFin (Voter k)).symm
  let P : Fin n → Ballot m := fun i => ranking e (v i)
  let u (a : Σ i, Fin (k i)) (i : Fin n) (c : Fin m) : ℝ := rivalWorth a (v i) (e.symm c)
  have hu (a) (i) : agrees (P i) (u a i) := worth_agrees e hf (by split; exacts [a.1.isLt.le,le_rfl]) _
  have hwel (a c) : welfare (u a) c = (∑ g, rivalWorth a g (e.symm c))/n := by
    unfold welfare
    rw [← v.sum_comp]
  -- the rival's own welfare
  have hown : ∑ a : Σ i, Fin (k i), x a.1 * welfare (u a) (e (.inl a)) =
      ∑ i, x i/((i.val:ℝ)+1) := by
    have h1 (a : Σ i, Fin (k i)) (g : Voter k) : rivalWorth (f:=f) a g (.inl a) =
        if g a.1 = a.2 then 1/((a.1.val:ℝ)+1) else 0 := by
      unfold rivalWorth worth key size
      by_cases h : g a.1 = a.2
      · simp [h]
      · simp [h]
    simp only [hwel,Equiv.symm_apply_apply,h1]
    calc _ = (∑ a : Σ i, Fin (k i), ∑ g : Voter k,
          x a.1 * if g a.1 = a.2 then 1/((a.1.val:ℝ)+1) else 0)/n := by
          rw [sum_div]
          exact sum_congr rfl fun a _ => by rw [mul_div_assoc',mul_sum]
      _ = (∑ g : Voter k, ∑ i, x i/((i.val:ℝ)+1))/n := by
          rw [sum_comm]
          congr 1
          refine sum_congr rfl fun g _ => ?_
          rw [Fintype.sum_sigma]
          refine sum_congr rfl fun i _ => ?_
          simp only [mul_ite,mul_zero]
          rw [sum_ite_eq]
          simp [div_eq_mul_inv]
      _ = _ := by
          rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hn'.ne']
  have hD : (∑ i, x i/((i.val:ℝ)+1))/W ≤ distortion T m limit := by
    refine le_distortion hm h0 hn fun ρ G hG hρ => ?_
    rw [div_le_iff₀ hW0]
    let Q (c : Fin m) : ℝ := sampled (T:=T) (fun _ : Fin n => (1:ℝ)/n) fun y => ρ.output (P ∘ y) c
    have hQ0 (c) : 0 ≤ Q c := sampled_nonneg (fun _ => by positivity) fun y =>
      (ρ.output_lottery _).1 c
    have hQ1 : ∑ c, Q c = 1 := by
      unfold Q
      rw [← sampled_sum]
      simp only [(ρ.output_lottery _).2]
      exact sampled_const (uniform_total hn) 1
    have hearn (a) : Reading.earned ρ P (u a) = ∑ c, Q c * welfare (u a) c := by
      unfold Reading.earned Q
      rw [sampled_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_comm,← sampled_mul]
      exact congrArg _ (funext fun y => mul_comm _ _)
    calc _ = ∑ a : Σ i, Fin (k i), x a.1 * welfare (u a) (e (.inl a)) := hown.symm
      _ ≤ ∑ a : Σ i, Fin (k i), x a.1 * (G * ∑ c, Q c * welfare (u a) c) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
            ((hρ P (u a) (hu a) _).trans_eq (by rw [hearn])) (hx a.1)
      _ = G * ∑ c, Q c * ∑ a : Σ i, Fin (k i), x a.1 * welfare (u a) c := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by ring
      _ ≤ G * ∑ c, Q c * W := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left ?_ (hQ0 c)) hG
          have h := hW (e.symm c)
          rw [sum_comm] at h
          calc _ = (∑ a : Σ i, Fin (k i), ∑ g, x a.1 * rivalWorth a g (e.symm c))/n := by
                rw [sum_div]
                exact sum_congr rfl fun a _ => by rw [hwel,mul_div_assoc',mul_sum]
            _ ≤ W := (div_le_iff₀ hn').mpr h
      _ = _ := by rw [← sum_mul,hQ1,one_mul]
  exact (div_le_iff₀ hW0).mp hD

/-- Column totals of the election. -/
theorem column_bound (hf : 0 < f) (hk : ∀ i, 0 < k i) {x : Fin r → ℝ} (hx : ∀ i, 0 ≤ x i) {W : ℝ}
    (h1 : (∑ i, k i*x i)/((r+f:ℕ):ℝ) ≤ W)
    (h2 : ∀ i : Fin r, ((∑ j : Fin r, if i ≤ j then x j/((j.val:ℝ)+1) else 0) +
      (∑ i, k i*x i)/((r+f:ℕ):ℝ))/k i ≤ W) (c : Name k f) :
    (∑ g : Voter k, ∑ a : Σ i, Fin (k i), x a.1 * rivalWorth a g c) ≤
      W * Fintype.card (Voter k) := by
  classical
  have hN : (0:ℝ) < ((r+f:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  -- one voter
  have hlong (j : Fin r) : ∑ _a : Fin (k j), x j*(1/((r+f:ℕ):ℝ)) = k j*x j/((r+f:ℕ):ℝ) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  rcases c with ⟨i,c⟩ | c
  · have hv (g : Voter k) : ∑ a : Σ i, Fin (k i), x a.1 * rivalWorth a g (.inl ⟨i,c⟩ : Name k f) ≤
        if g i = c then (∑ j : Fin r, if i ≤ j then x j/((j.val:ℝ)+1) else 0) +
          (∑ i, k i*x i)/((r+f:ℕ):ℝ) else 0 := by
      by_cases hg : g i = c
      · rw [if_pos hg,Fintype.sum_sigma,sum_div,← sum_add_distrib]
        refine sum_le_sum fun j _ => ?_
        rw [← hlong j]
        have h3 (a : Fin (k j)) : x j * rivalWorth ⟨j,a⟩ g (.inl ⟨i,c⟩ : Name k f) ≤
            (if g j = a then (if i ≤ j then x j/((j.val:ℝ)+1) else 0) else 0) +
              x j*(1/((r+f:ℕ):ℝ)) := by
          have h5 : 0 ≤ x j*(1/((r+f:ℕ):ℝ)) := mul_nonneg (hx j) (by positivity)
          unfold rivalWorth worth key size
          by_cases ha : g j = a
          · simp only [ha,hg,if_true]
            by_cases hij : i ≤ j
            · rw [if_pos (Fin.le_def.mp hij),if_pos j.isLt,if_pos hij]
              push_cast
              have : x j*(1/((j.val:ℝ)+1)) = x j/((j.val:ℝ)+1) := by ring
              rw [this]; push_cast at h5; linarith
            · rw [if_neg (fun h => hij (Fin.le_def.mpr h)),if_neg hij,mul_zero,zero_add]
              exact h5
          · simp only [ha,hg,if_true,if_false,lt_irrefl,zero_add]
            split
            · exact le_rfl
            · rw [mul_zero]; exact h5
        refine (sum_le_sum fun a _ => h3 a).trans_eq ?_
        rw [sum_add_distrib,sum_ite_eq]
        simp
      · rw [if_neg hg]
        refine le_of_eq (sum_eq_zero fun a _ => ?_)
        have : rivalWorth a g (.inl ⟨i,c⟩ : Name k f) = 0 := by
          unfold rivalWorth worth key
          simp only [hg,if_false]
          refine if_neg ?_
          split
          · have := a.1.isLt; omega
          · omega
        rw [this,mul_zero]
    refine (sum_le_sum fun g _ => hv g).trans ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hcount : ((univ.filter fun g : Voter k => g i = c).card:ℝ) * k i =
        Fintype.card (Voter k) := by
      have h6 : (univ.filter fun g : Voter k => g i = c) =
          Fintype.piFinset fun j => if h : j = i then {h ▸ c} else univ := by
        ext g
        simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
        constructor
        · intro h j
          by_cases hj : j = i
          · subst hj; simp [h]
          · simp [hj]
        · intro h
          simpa using h i
      rw [h6,Fintype.card_piFinset,Fintype.card_pi]
      rw [← mul_prod_erase univ (fun j => Fintype.card (Fin (k j))) (mem_univ i),
        ← mul_prod_erase univ _ (mem_univ i)]
      rw [dif_pos rfl,card_singleton,one_mul,Fintype.card_fin]
      rw [prod_congr rfl fun j hj => by rw [dif_neg (mem_erase.mp hj).1,card_univ]]
      push_cast; ring
    have hki : (0:ℝ) < k i := Nat.cast_pos.mpr (hk i)
    rw [← hcount]
    have h7 := h2 i
    rw [div_le_iff₀ hki] at h7
    calc _ ≤ ((univ.filter fun g : Voter k => g i = c).card:ℝ) * (W*k i) :=
          mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg _)
      _ = _ := by ring
  · have hv (g : Voter k) : ∑ a : Σ i, Fin (k i), x a.1 * rivalWorth a g (.inr c : Name k f) ≤ W := by
      refine le_trans ?_ h1
      rw [Fintype.sum_sigma,sum_div]
      refine sum_le_sum fun j _ => ?_
      rw [← hlong j]
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hx j)
      unfold rivalWorth worth key size
      by_cases ha : g j = a
      · simp only [ha,if_true]
        rw [if_neg (not_le.mpr j.isLt)]; positivity
      · simp [ha]
    refine (sum_le_sum fun g _ => hv g).trans_eq ?_
    rw [sum_const,card_univ,nsmul_eq_mul]; ring

#print axioms full_bound
#print axioms column_bound
#print axioms worth_agrees
end JointRanks.Rankings
