import FixedReads

/-! Rules that read a single position, chosen in advance. The harmonic choice
covers the utilities on a set of ranks. A choice that puts enough expected
mass before a rival covers the ballots where this happens. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {T m n : ℕ} {limit : Asked T m → Prop}

/-- The part of a candidate's mean utility earned at the ranks in I. -/
def part (P : Fin n → Ballot m) (u : Fin n → Fin m → ℝ) (I : Finset (Fin m)) (a : Fin m) : ℝ :=
  (∑ i, if (P i).symm a ∈ I then u i a else 0) / n

/-- Mean mass placed on a name when positions are chosen with weights v. -/
def load (P : Fin n → Ballot m) (v : Fin m → ℝ) (c : Fin m) : ℝ :=
  (∑ i, v ((P i).symm c)) / n

theorem utility_rank {b : Ballot m} {u : Fin m → ℝ} (h : agrees b u) (a : Fin m) :
    (((b.symm a).val:ℝ)+1) * u a ≤ 1 := by
  have hs : ∑ r ∈ Iic (b.symm a), u a ≤ ∑ r ∈ Iic (b.symm a), u (b r) :=
    sum_le_sum fun r hr => by simpa using h.2.2 r (b.symm a) (mem_Iic.mp hr)
  have ht : ∑ r ∈ Iic (b.symm a), u (b r) ≤ ∑ r, u (b r) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => h.1 _
  rw [Equiv.sum_comp b u,h.2.1] at ht
  have := hs.trans ht
  simpa [sum_const,Fin.card_Iic] using this

theorem utility_le {b : Ballot m} {u : Fin m → ℝ} (h : agrees b u) (a : Fin m) :
    u a ≤ 1/(((b.symm a).val:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact utility_rank h a

theorem load_nonneg (P : Fin n → Ballot m) {v : Fin m → ℝ} (hv : ∀ r, 0 ≤ v r) (c : Fin m) :
    0 ≤ load P v c := div_nonneg (sum_nonneg fun _ _ => hv _) (Nat.cast_nonneg _)

theorem part_nonneg {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) (I : Finset (Fin m)) (a : Fin m) : 0 ≤ part P u I a :=
  div_nonneg (sum_nonneg fun i _ => by split; exacts [(hu i).1 a,le_rfl]) (Nat.cast_nonneg _)

theorem part_le {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) (I : Finset (Fin m)) (a : Fin m) :
    part P u I a ≤ welfare u a :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => by split; exacts [le_rfl,(hu i).1 a])
    (Nat.cast_nonneg _)

theorem welfare_split {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) {L : Type} (s : Finset L) (I : L → Finset (Fin m))
    (hI : ∀ r, ∃ l ∈ s, r ∈ I l) (a : Fin m) :
    welfare u a ≤ ∑ l ∈ s, part P u (I l) a := by
  unfold welfare part
  rw [← sum_div,sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  obtain ⟨l,hl,hr⟩ := hI ((P i).symm a)
  have h := single_le_sum (f:=fun l => if (P i).symm a ∈ I l then u i a else 0)
    (fun l _ => by split; exacts [(hu i).1 a,le_rfl]) hl
  simpa [hr] using h

theorem single_rule (j : Fin T) (h1 : ∀ r : Fin m, limit fun i => if i = j then {r} else ∅)
    (v : Fin m → ℝ) (hv : lottery v) :
    ∃ r : Rule T m limit, r.Early ∧ ∀ n : ℕ, 0 < n → ∀ (P : Fin n → Ballot m) (u : Fin n → Fin m → ℝ),
      earned r P u = ∑ c, load P v c * welfare u c := by
  classical
  obtain ⟨r,he,hr⟩ := fixed_rule (T:=T) (m:=m) (limit:=limit) v hv.1 hv.2
    (fun r i => if i = j then {r} else ∅) h1
    (fun r x c => if c = x j r then 1 else 0)
    (fun r x => ⟨fun c => by dsimp only; split <;> norm_num,by simp⟩)
    (fun r x y h => by
      have := h j r (by simp)
      simp [this])
  refine ⟨r,he,fun n hn P u => ?_⟩
  unfold earned load
  simp only [hr,Function.comp_apply]
  rw [sampled_sum univ fun c x => (∑ i, v i * if c = P (x j) i then 1 else 0) * welfare u c]
  refine sum_congr rfl fun c _ => ?_
  rw [sampled_one_draw (uniform_total hn) j
    (fun ω => (∑ i, v i * if c = P ω i then 1 else 0) * welfare u c)]
  rw [← mul_sum,← sum_mul,← mul_assoc,one_div,inv_mul_eq_div]
  congr 2
  refine sum_congr rfl fun ω _ => ?_
  have h (i : Fin m) : (c = P ω i) ↔ i = (P ω).symm c := by
    rw [Equiv.eq_symm_apply]; exact eq_comm
  simp [h]

theorem uniform_rule (hm : 0 < m) (h0 : limit fun _ => ∅) :
    ∃ r : Rule T m limit, r.Early ∧ ∀ n : ℕ, 0 < n → ∀ (P : Fin n → Ballot m) (u : Fin n → Fin m → ℝ),
      (∀ i, agrees (P i) (u i)) → earned r P u = 1/m := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨r,he,hr⟩ := fixed_rule (T:=T) (m:=m) (limit:=limit) (I:=Unit) (fun _ => 1)
    (fun _ => zero_le_one) (by simp) (fun _ _ => ∅) (fun _ => h0) (fun _ _ _ => 1/m)
    (fun _ _ => ⟨fun _ => by positivity,by simp [hp.ne']⟩) (fun _ _ _ _ => rfl)
  refine ⟨r,he,fun n hn P u hu => ?_⟩
  unfold earned
  simp only [hr,Fintype.sum_unique,one_mul,← mul_sum,welfare_total hn hu,mul_one]
  exact sampled_const (uniform_total hn) _

/-- Total of 1/j over a set of ranks. -/
def harmonicMass (I : Finset (Fin m)) : ℝ := ∑ r ∈ I, 1/((r.val:ℝ)+1)

def harmonic (I : Finset (Fin m)) (r : Fin m) : ℝ :=
  if r ∈ I then 1/((r.val:ℝ)+1) / harmonicMass I else 0

theorem harmonicMass_pos {I : Finset (Fin m)} (h : I.Nonempty) : 0 < harmonicMass I :=
  sum_pos (fun _ _ => by positivity) h

theorem harmonic_lottery {I : Finset (Fin m)} (h : I.Nonempty) : lottery (harmonic I) := by
  have hp := harmonicMass_pos h
  refine ⟨fun r => by unfold harmonic; split <;> positivity,?_⟩
  unfold harmonic
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div]
  exact div_self hp.ne'

theorem part_harmonic {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) {I : Finset (Fin m)} (h : I.Nonempty) (a : Fin m) :
    part P u I a ≤ harmonicMass I * load P (harmonic I) a := by
  have hp := harmonicMass_pos h
  unfold part load
  rw [← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
  unfold harmonic
  split
  · rw [mul_div_cancel₀ _ hp.ne']
    exact utility_le (hu i) a
  · simp

/-- Half harmonic and half uniform choice covers the ranks in I. -/
theorem harmonic_cover (hm : 0 < m) {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) {I : Finset (Fin m)} (h : I.Nonempty) (a : Fin m) :
    let s := √((m:ℝ) * harmonicMass I)
    part P u I a ≤ s/2 * (∑ c, load P (harmonic I) c * welfare u c) + s/2 * (1/m) := by
  intro s
  have hp := harmonicMass_pos h
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs : 0 < s := sqrt_pos.mpr (mul_pos hm' hp)
  have hsq : s^2 = m * harmonicMass I := sq_sqrt (mul_pos hm' hp).le
  set A := part P u I a
  set E := ∑ c, load P (harmonic I) c * welfare u c
  have hA : 0 ≤ A := part_nonneg hu I a
  have hl := load_nonneg P (harmonic_lottery h).1
  have h1 : load P (harmonic I) a * welfare u a ≤ E :=
    single_le_sum (f:=fun c => load P (harmonic I) c * welfare u c)
      (fun c _ => mul_nonneg (hl c) (welfare_nonneg hu c)) (mem_univ a)
  have h2 : A * A ≤ harmonicMass I * E := by
    calc A * A ≤ (harmonicMass I * load P (harmonic I) a) * welfare u a :=
          mul_le_mul (part_harmonic hu h a) (part_le hu I a) hA (mul_nonneg hp.le (hl a))
      _ ≤ harmonicMass I * E := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h1 hp.le
  have h3 : 2*A*s ≤ s^2*E + harmonicMass I := by
    have hq : 0 ≤ (m:ℝ) * (m*A^2 + harmonicMass I - 2*A*s) := by
      nlinarith [sq_nonneg (m*A - s)]
    have := nonneg_of_mul_nonneg_right hq hm'
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_left h2 hm'.le]
  have hr : s/2 * E + s/2*(1/m) = (s^2*E + harmonicMass I)/(2*s) := by
    field_simp
    rw [hsq]
    ring
  rw [hr,le_div_iff₀ (by positivity)]
  linarith

/-- Ballots with mass at least θ placed before a are covered by mass 1/θ. -/
theorem heavy_cover {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) {v : Fin m → ℝ} (hv : ∀ r, 0 ≤ v r) (a : Fin m) (θ : ℝ)
    (s : Finset (Fin n))
    (h : ∀ i ∈ s, θ ≤ ∑ c with (P i).symm c < (P i).symm a, load P v c) :
    θ * ((∑ i ∈ s, u i a) / n) ≤ ∑ c, load P v c * welfare u c := by
  have hl := load_nonneg P hv
  have he : ∑ c, load P v c * welfare u c = (∑ i, ∑ c, load P v c * u i c) / n := by
    unfold welfare
    rw [sum_comm,sum_div]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_div_assoc',mul_sum]
  rw [he,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum fun i hi => ?_)
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ =>
      sum_nonneg fun c _ => mul_nonneg (hl c) ((hu i).1 c))
  calc θ * u i a ≤ (∑ c with (P i).symm c < (P i).symm a, load P v c) * u i a :=
        mul_le_mul_of_nonneg_right (h i hi) ((hu i).1 a)
    _ ≤ ∑ c with (P i).symm c < (P i).symm a, load P v c * u i c := by
        rw [sum_mul]
        refine sum_le_sum fun c hc => mul_le_mul_of_nonneg_left ?_ (hl c)
        have := (hu i).2.2 _ _ (mem_filter.mp hc).2.le
        simpa using this
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun c _ _ =>
        mul_nonneg (hl c) ((hu i).1 c)

/-- Utilities at ranks from k on are covered by uniform choice. -/
theorem tail_part (hn : 0 < n) {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) {I : Finset (Fin m)} {k : ℕ} (hk : 0 < k)
    (h : ∀ r ∈ I, k ≤ r.val) (a : Fin m) : part P u I a ≤ 1/k := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hk' : (0:ℝ) < k := Nat.cast_pos.mpr hk
  unfold part
  rw [div_le_iff₀ hn']
  refine (sum_le_card_nsmul univ _ ((1:ℝ)/k) fun i _ => ?_).trans_eq (by simp [mul_comm])
  split
  · rename_i hi
    refine (utility_le (hu i) a).trans (one_div_le_one_div_of_le hk' ?_)
    have : (k:ℝ) ≤ ((P i).symm a).val := by exact_mod_cast h _ hi
    linarith
  · positivity

#print axioms JointRanks.Reading.single_rule
#print axioms JointRanks.Reading.harmonic_cover
#print axioms JointRanks.Reading.heavy_cover
end JointRanks.Reading
