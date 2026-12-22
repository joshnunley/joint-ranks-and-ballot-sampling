import ProbeCount
import Blocks
import Climb

/-! One update reads the first ranks of a ballot, a uniform set of positions in a
random block and independent uniform probes from the ranks up to the end of the
block. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real JointRanks.Reading

/-- Blocks of ranks and the numbers of positions read. -/
structure Plan (m : ℕ) where
  b : ℕ
  h : ℕ
  u : ℕ
  n : ℕ
  cut : ℕ → ℕ
  some : 0 < b
  draw : 0 < u
  head : h ≤ cut 0
  room : ∀ i < b, u ≤ cut (i+1) - cut i
  last : cut b ≤ m
  twice : ∀ i < b, cut (i+1) ≤ 2 * cut i
  deep : n + 1 ≤ cut 0

namespace Plan
variable {m : ℕ} (D : Plan m)

theorem cut_lt {i : ℕ} (hi : i < D.b) : D.cut i < D.cut (i+1) := by
  have := D.room i hi; have := D.draw; omega

theorem cut_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ D.b) : D.cut i ≤ D.cut j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (ih (by omega)).trans (D.cut_lt (by omega)).le

theorem cut_le (i : Fin D.b) : D.cut (i.val+1) ≤ m :=
  (D.cut_mono (Nat.succ_le_of_lt i.isLt) le_rfl).trans D.last

theorem cut_pos (i : Fin D.b) : 0 < D.cut i := by
  have := D.cut_mono (Nat.zero_le i.val) i.isLt.le; have := D.deep; omega

theorem next_pos (i : Fin D.b) : 0 < D.cut (i.val+1) := (D.cut_pos i).trans (D.cut_lt i.isLt)

instance (i : Fin D.b) : Nonempty (Fin (D.cut (i.val+1))) := ⟨⟨0,D.next_pos i⟩⟩

def block (i : Fin D.b) : Finset (Fin m) := ranksIn m (D.cut i) (D.cut (i.val+1))
def size (i : Fin D.b) : ℕ := D.cut (i.val+1) - D.cut i

theorem mem_block {i : Fin D.b} {r : Fin m} :
    r ∈ D.block i ↔ D.cut i ≤ r.val ∧ r.val < D.cut (i.val+1) := by simp [block,ranksIn]

theorem block_card (i : Fin D.b) : (D.block i).card = D.size i := ranksIn_card (D.cut_le i)

theorem size_room (i : Fin D.b) : D.u ≤ (D.block i).card := by
  rw [block_card]; exact D.room i i.isLt

theorem size_pos (i : Fin D.b) : 0 < D.size i := D.draw.trans_le (D.room i i.isLt)

theorem size_le (i : Fin D.b) : D.size i ≤ D.cut i := by
  have := D.twice i i.isLt; unfold size; omega

theorem block_unique {i j : Fin D.b} {r : Fin m} (hi : r ∈ D.block i) (hj : r ∈ D.block j) : i = j := by
  rw [mem_block] at hi hj
  by_contra h
  rcases lt_or_gt_of_ne (fun e => h (Fin.ext e)) with h | h
  · have := D.cut_mono (Nat.succ_le_of_lt h) j.isLt.le; simp only [Nat.succ_eq_add_one] at this; omega
  · have := D.cut_mono (Nat.succ_le_of_lt h) i.isLt.le; simp only [Nat.succ_eq_add_one] at this; omega

theorem block_exists {r : Fin m} (h0 : D.cut 0 ≤ r.val) (h1 : r.val < D.cut D.b) :
    ∃ i, r ∈ D.block i := by
  have h2 : ∀ j ≤ D.b, r.val < D.cut j → ∃ i, r ∈ D.block i := by
    intro j
    induction j with
    | zero => intro _ h; omega
    | succ j ih =>
      intro hj h
      by_cases h3 : r.val < D.cut j
      · exact ih (by omega) h3
      · exact ⟨⟨j,by omega⟩,D.mem_block.mpr ⟨not_lt.mp h3,h⟩⟩
  exact h2 D.b le_rfl h1

/-- A position lies in at most one block. -/
theorem block_sum (r : Fin m) (q : Fin D.b → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i, r ∈ D.block i → q i ≤ M) : ∑ i, (if r ∈ D.block i then q i else 0) ≤ M := by
  by_cases he : ∃ i, r ∈ D.block i
  · obtain ⟨i,hi⟩ := he
    rw [sum_eq_single i (fun j _ hj => if_neg fun hr => hj (D.block_unique hr hi))
      fun hn => absurd (mem_univ i) hn,if_pos hi]
    exact h i hi
  · exact (sum_eq_zero fun i _ => if_neg fun hr => he ⟨i,hr⟩).trans_le hM

theorem block_at {i : Fin D.b} {r : Fin m} (hi : r ∈ D.block i) (q : Fin D.b → ℝ) :
    ∑ j, (if r ∈ D.block j then q j else 0) = q i := by
  rw [sum_eq_single i (fun j _ hj => if_neg fun hr => hj (D.block_unique hr hi))
    fun hn => absurd (mem_univ i) hn,if_pos hi]

abbrev Step := Σ i : Fin D.b, Windows (D.block i) D.u × (Fin D.n → Fin (D.cut (i.val+1)))

def stepW (ω : D.Step) : ℝ := 1/(D.b:ℝ) *
  (windowWeight (D.block ω.1) D.u ω.2.1 * (1/(D.cut (ω.1.val+1):ℝ)^D.n))

theorem stepW_nonneg (ω : D.Step) : 0 ≤ D.stepW ω := by unfold stepW windowWeight; positivity

theorem step_sum (F : D.Step → ℝ) : ∑ ω, D.stepW ω * F ω = 1/(D.b:ℝ) * ∑ i, ∑ U,
    windowWeight (D.block i) D.u U * ∑ f, 1/(D.cut (i.val+1):ℝ)^D.n * F ⟨i,U,f⟩ := by
  rw [Fintype.sum_sigma,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  unfold stepW; ring

theorem step_total : ∑ ω, D.stepW ω = 1 := by
  have h := D.step_sum fun _ => 1
  simp only [mul_one] at h
  rw [h]
  have h1 (i : Fin D.b) : ∑ _f : Fin D.n → Fin (D.cut (i.val+1)), 1/(D.cut (i.val+1):ℝ)^D.n = 1 := by
    have : (0:ℝ) < D.cut (i.val+1) := Nat.cast_pos.mpr (D.next_pos i)
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul]
    push_cast; field_simp
  simp only [h1,mul_one,window_total (D.size_room _),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : (0:ℝ) < D.b := Nat.cast_pos.mpr D.some
  field_simp

instance : Nonempty D.Step := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := D.step_total
  rw [Fintype.sum_empty] at this
  exact zero_ne_one this

variable [NeZero m]

/-- Members of S on the ballot B by position. -/
def member (S : Finset (Fin m)) (B : Ballot m) (j : ℕ) : Prop := B (pos m j) ∈ S

instance (S : Finset (Fin m)) (B : Ballot m) : DecidablePred (member S B) := fun _ =>
  inferInstanceAs (Decidable (_ ∈ S))

/-- Probes that name a member of S before position r. -/
def found (S : Finset (Fin m)) (B : Ballot m) {n k : ℕ} (r : ℕ) (f : Fin n → Fin k) : ℕ :=
  hits (fun p : Fin k => p.val < r ∧ member S B p.val) f

omit [NeZero m] in
theorem fin_count (s : ℕ → Prop) [DecidablePred s] {r k : ℕ} (hr : r ≤ k) :
    (univ.filter fun p : Fin k => p.val < r ∧ s p.val).card = count s r := by
  unfold count
  refine card_bij (fun p _ => p.val) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter,mem_univ,true_and] at hp
    simpa using hp
  · intro p _ q _ h; exact Fin.ext h
  · intro j hj
    simp only [mem_filter,mem_range] at hj
    exact ⟨⟨j,by omega⟩,by simpa using hj,rfl⟩

/-- Mean over one update of a function of the probes at a sampled position. -/
theorem step_mean (S : Finset (Fin m)) (B : Ballot m) (r : Fin m) (g : Fin D.b → ℕ → ℝ) :
    ∑ ω : D.Step, D.stepW ω * (if r ∈ ω.2.1.1 then g ω.1 (found S B r.val ω.2.2) else 0) =
      ∑ i, if r ∈ D.block i then D.u/((D.b:ℝ)*D.size i) *
        ∑ c ∈ range (D.n+1), chance D.n (count (member S B) r.val/(D.cut (i.val+1):ℝ)) c * g i c
      else 0 := by
  rw [D.step_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hr : r ∈ D.block i
  · have h1 := (D.mem_block.mp hr).2
    have h2 : ∑ f : Fin D.n → Fin (D.cut (i.val+1)), 1/(D.cut (i.val+1):ℝ)^D.n * g i (found S B r.val f) =
        ∑ c ∈ range (D.n+1), chance D.n (count (member S B) r.val/(D.cut (i.val+1):ℝ)) c * g i c := by
      have h := probe_mean (fun p : Fin (D.cut (i.val+1)) => p.val < r.val ∧ member S B p.val) D.n (g i)
      rw [fin_count _ h1.le,Fintype.card_fin] at h
      exact h
    rw [if_pos hr]
    set E := ∑ c ∈ range (D.n+1), chance D.n (count (member S B) r.val/(D.cut (i.val+1):ℝ)) c * g i c
    have h3 (U : Windows (D.block i) D.u) : windowWeight (D.block i) D.u U *
        ∑ f : Fin D.n → Fin (D.cut (i.val+1)), 1/(D.cut (i.val+1):ℝ)^D.n *
          (if r ∈ U.1 then g i (found S B r.val f) else 0) =
        (windowWeight (D.block i) D.u U * if r ∈ U.1 then 1 else 0) * E := by
      split
      · rw [h2,mul_one]
      · simp
    simp only [h3]
    have h4 := window_inclusion D.draw (D.size_room i) r
    rw [if_pos hr,D.block_card] at h4
    rw [← sum_mul,show ∑ U : Windows (D.block i) D.u, (windowWeight (D.block i) D.u U *
      if r ∈ U.1 then 1 else 0) = (D.u:ℝ)/D.size i from h4]
    field_simp
  · rw [if_neg hr]
    have h3 (U : Windows (D.block i) D.u) : r ∉ U.1 := fun h => hr ((mem_powersetCard.mp U.2).1 h)
    simp [h3]

#print axioms JointRanks.Degree.Plan.step_total
#print axioms JointRanks.Degree.Plan.step_mean
end Plan
end JointRanks.Degree
