import RankVisible
import RankWelfare

/-! The charge oracle is evaluated at the current normalized weights, then
averaged, then rounded. The recurrence defines all rounds so that no
extension or stopping hypothesis is needed. -/
noncomputable section
namespace JointRanks
open Finset
variable {m : ℕ} [NeZero m] {Ω : Type} [Fintype Ω]
    (b : Ω → Equiv.Perm (Fin m)) (p : Ω → ℝ) (D r n : ℕ) (l : ℝ)

def stepGain (w : Fin m → ℝ) (i : Fin m) :=
  rounded m (avg p (fun ω => bill D r n (b ω) (fun a => l * prob w a)) i)

def play : ℕ → Fin m → ℝ
  | 0 => fun _ => 1
  | t+1 => fun i =>
    let w := play t
    w i * (1 + 1/(m:ℝ) * stepGain b p D r n l w i)

def charge (t : ℕ) (ω : Ω) :=
  bill D r n (b ω) (fun i => l * prob (play b p D r n l t) i)

def gain := roundGain m p (charge b p D r n l)

theorem play_eq (t : ℕ) :
    play b p D r n l t = weights (1/m) (gain b p D r n l) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [weights,← ih]
    rfl

theorem play_pos (t : ℕ) (i : Fin m) : 0 < prob (play b p D r n l t) i := by
  have hg (s j) : 0 ≤ gain b p D r n l s j := by
    unfold gain roundGain rounded
    positivity
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hw := weight_pos (one_div_pos.mpr hm) hg t
  rw [play_eq]
  exact div_pos (hw i) (total_pos hw i)

theorem matching_gains {Ω' : Type} [Fintype Ω'] (b' : Ω' → Equiv.Perm (Fin m))
    (q : Ω' → ℝ) (h : ∀ y, avg p (fun ω => bill D r n (b ω) y) =
        avg q (fun ω => bill D r n (b' ω) y)) :
    gain b p D r n l = gain b' q D r n l := by
  have hs (w) : stepGain b p D r n l w = stepGain b' q D r n l w := by
    funext i
    unfold stepGain
    rw [h]
  have he (t) : play b p D r n l t = play b' q D r n l t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [play,ih,hs]
  funext t
  change stepGain b p D r n l (play b p D r n l t) =
         stepGain b' q D r n l (play b' q D r n l t)
  rw [he,hs]

theorem gain_visible {q : Ω → ℝ} {d : ℕ} (hd : 0 < D)
    (hu : r+D ≤ d) (hm : d ≤ m) (h : exactTables b p q d) :
    gain b p D r n l = gain b q D r n l := by
  exact matching_gains b p D r n l b q
    (fun y => bill_visible y b p q hd hu (by simpa using hm) h)

variable (T : ℕ)

def pad := univ.sup' univ_nonempty (mean T (gain b p D r n l)) + omitCost m (r+n)

def output := lottery l (pad b p D r n l T) T (trialMeasure l m (gain b p D r n l))

theorem ballot_trial (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (ht : 0 < T) (hl : 0 < l) (hd : 0 < D) (hj : 0 < r+n) (h : r+n ≤ m) :
    let P := output b p D r n l T
    let c := pad b p D r n l T
    (∀ i, 0 ≤ P i) ∧ (∑ i, P i) = 1 ∧
    c ≤ V (allowance ((r:ℝ)+1) (r+n:ℕ) D / 4)/l +
      1/m + 2/m + m * Real.log m / T + omitCost m (r+n) ∧
    ∀ u : Ω → Fin m → ℝ, (∀ ω, agrees (b ω) (u ω)) →
      ∀ a, avg p u a ≤ (l + m * c) * ∑ i, P i * avg p u i := by
  have hy (t i) := mul_nonneg hl.le (play_pos b p D r n l t i).le
  have hf (t ω i) : 0 ≤ charge b p D r n l t ω i ∧
      charge b p D r n l t ω i ≤ 1 :=
    rank_bounds (z:=ranked (b ω) (fun j => l * prob (play b p D r n l t) j))
      hd (fun _ => hy _ _)
  have hc (t : ℕ) (_ : t < T) (ω : Ω) :
      decomposition l (r+n:ℕ) D r n (prob (weights (1/m) (gain b p D r n l) t))
        (charge b p D r n l t ω) := by
    rw [← play_eq]
    exact bill_split (b ω) h (hy t)
  have hb (i) : mean T (gain b p D r n l) i + omitCost m (r+n) ≤ pad b p D r n l T :=
    add_le_add_left (le_sup' _ (mem_univ i)) _
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (mean T (gain b p D r n l))
  have ha : ∃ i, pad b p D r n l T = mean T (gain b p D r n l) i + omitCost m (r+n) :=
    ⟨i,congrArg (· + omitCost m (r+n)) hi⟩
  have hm : 1 ≤ (m:ℝ) := by exact_mod_cast NeZero.pos m
  obtain ⟨h₁,h₂,h₃,h₄⟩ := finite_trial hp hs ht hl (omit_nonneg m (r+n))
    (by simp : (m:ℝ) = Fintype.card (Fin m)) hm
    (by exact_mod_cast hj : 1 ≤ ((r+n:ℕ):ℝ)) hd hf hc hb ha
  refine ⟨h₁,h₂,h₃,fun u hu => h₄ u (fun ω => (hu ω).2.1) ?_⟩
  intro t _ a ω
  change u ω a - ∑ i, trialMeasure l m (gain b p D r n l) t i * u ω i ≤ _
  unfold trialMeasure
  rw [← play_eq]
  exact bill_welfare hd hj (hu ω) (hy t) a

#print axioms play_eq
#print axioms play_pos
#print axioms matching_gains
#print axioms gain_visible
#print axioms ballot_trial
end JointRanks
