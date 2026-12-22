import RealLaw
import FillLaw

/-! A lottery that serves every rival. If the chance of any few entries on one ballot
is at most λ times a weight that does not depend on the rival, and this weight cannot
increase along a read, then T draws elect every candidate with a chance of at most
λ^T times a fixed lottery. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {T m d : ℕ} {Ω : Type} [Fintype Ω]

/-- Chance that the ballot of a voter has the entries E. -/
def hit (w : Ω → ℝ) (B : Ω → Ballot m) (E : Entries (Fin m)) : ℝ :=
  ∑ ω, w ω * if matches_ E (B ω) then 1 else 0

theorem hit_nonneg {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (B : Ω → Ballot m) (E : Entries (Fin m)) :
    0 ≤ hit w B E := sum_nonneg fun ω _ => mul_nonneg (hw ω) (by split <;> norm_num)

theorem hit_split (w : Ω → ℝ) (B : Ω → Ballot m) (E : Entries (Fin m)) (i : Fin m) :
    ∑ c, hit w B (insert (i,c) E) = hit w B E := by
  unfold hit
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [matches_insert]
  by_cases hm : matches_ E (B ω) <;> simp [hm]

theorem hit_empty {w : Ω → ℝ} (hw : ∑ ω, w ω = 1) (B : Ω → Ballot m) : hit w B ∅ = 1 := by
  have hm (ω) : matches_ ∅ (B ω) := fun e he => absurd he (notMem_empty e)
  simp only [hit,hm,if_true,mul_one,hw]

/-- A weight of entries that cannot increase when one of at most d positions is read. -/
structure Falls (d : ℕ) (F : Entries (Fin m) → ℝ) : Prop where
  nonneg : ∀ E, 0 ≤ F E
  start : F ∅ ≤ 1
  step : ∀ E i, (insert i (places E)).card ≤ d → ∑ c, F (insert (i,c) E) ≤ F E

theorem hit_falls {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1) (B : Ω → Ballot m) :
    Falls d (hit w B) where
  nonneg := hit_nonneg hw B
  start := (hit_empty h1 B).le
  step E i _ := (hit_split w B E i).le

/-- Total weight of the leaves that elect c. -/
def leaf (F : Entries (Fin m) → ℝ) : Tree T m → History T m → Fin m → ℝ
  | .stop q, S, c => (∏ j, F (S j)) * q c
  | .ask j r t, S, c => ∑ a, leaf F (t a) (grow S j r a) c

def Inside (S : History T m) (R : Asked T m) : Prop := ∀ j, places (S j) ⊆ R j

theorem inside_grow {S : History T m} {R : Asked T m} (h : Inside S R) (j : Fin T) (i c : Fin m) :
    Inside (grow S j i c) (Function.update R j (insert i (R j))) := by
  intro k
  by_cases hk : k = j
  · subst hk
    rw [grow,Function.update_self,Function.update_self,places_insert]
    exact insert_subset_insert _ (h k)
  · rw [grow,Function.update_of_ne hk,Function.update_of_ne hk]
    exact h k

theorem leaf_nonneg {F : Entries (Fin m) → ℝ} (hF : Falls d F) {t : Tree T m} {R : Asked T m}
    (ht : t.legal (perDraw d) R) (S : History T m) (c : Fin m) : 0 ≤ leaf F t S c := by
  induction t generalizing R S with
  | stop q => exact mul_nonneg (prod_nonneg fun j _ => hF.nonneg _) (ht.2.1 c)
  | ask j r t ih => exact sum_nonneg fun a _ => ih a (ht a) _

theorem leaf_total {F : Entries (Fin m) → ℝ} (hF : Falls d F) {t : Tree T m} {R : Asked T m}
    (ht : t.legal (perDraw d) R) {S : History T m} (hS : Inside S R) :
    ∑ c, leaf F t S c ≤ ∏ j, F (S j) := by
  induction t generalizing R S with
  | stop q =>
    simp only [leaf]
    rw [← mul_sum,ht.2.2,mul_one]
  | ask j r t ih =>
    simp only [leaf]
    rw [sum_comm]
    refine (sum_le_sum fun a _ => ih a (ht a) (inside_grow hS j r a)).trans ?_
    simp only [grow_prod fun _ => F]
    rw [← sum_mul,← mul_prod_erase univ (fun k => F (S k)) (mem_univ j)]
    refine mul_le_mul_of_nonneg_right (hF.step _ _ ?_) (prod_nonneg fun k _ => hF.nonneg _)
    have h1 := legal_limit (Fin.pos r) (closed_perDraw d) _ _ (ht r) j
    rw [Function.update_self] at h1
    exact (card_le_card (insert_subset_insert _ (hS j))).trans h1

/-- The chance of electing c is at most the weight of its leaves. -/
theorem leaf_bound {F : Entries (Fin m) → ℝ} (_hF : Falls d F) {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {B : Ω → Ballot m} {lam : ℝ}
    (hc : ∀ E, (places E).card ≤ d → hit w B E ≤ lam * F E) {t : Tree T m} {R : Asked T m}
    (ht : t.legal (perDraw d) R) {S : History T m} (hS : Inside S R) (c : Fin m) :
    sampled w (fun x => fits S (fun j => B (x j)) * t.run (fun j => B (x j)) c) ≤
      lam^T * leaf F t S c := by
  induction t generalizing R S with
  | stop q =>
    simp only [Tree.run,leaf]
    have h1 := sampled_prod (p:=w) (fun (j : Fin T) ω => if matches_ (S j) (B ω) then (1:ℝ) else 0)
    have h2 : sampled w (fun x => fits S (fun j => B (x j)) * q c) = (∏ j, hit w B (S j)) * q c := by
      rw [sampled_mul_right]
      congr 1
    rw [h2,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (ht.2.1 c)
    calc _ ≤ ∏ j, lam * F (S j) := prod_le_prod (fun j _ => hit_nonneg hw B _) fun j _ =>
          hc _ ((card_le_card (hS j)).trans (ht.1 j))
      _ = _ := by rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  | ask j r t ih =>
    simp only [leaf]
    rw [mul_sum]
    refine le_trans (le_of_eq ?_) (sum_le_sum fun a _ => ih a (ht a) (inside_grow hS j r a))
    rw [← sampled_sum]
    refine congrArg _ (funext fun x => ?_)
    exact fits_split S (fun j => B (x j)) j r fun a => (t a).run (fun j => B (x j)) c

/-- One lottery bounds the outcome under every law that is covered by F. -/
theorem shared_lottery {F : Entries (Fin m) → ℝ} (hF : Falls d F) (B : Ω → Ballot m)
    (ρ : Rule T m (perDraw d)) :
    ∃ q : Fin m → ℝ, (∀ c, 0 ≤ q c) ∧ ∑ c, q c ≤ 1 ∧ ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) → ∀ lam : ℝ,
      (∀ E, (places E).card ≤ d → hit w B E ≤ lam * F E) →
      ∀ c, emitted w ρ B c ≤ lam^T * q c := by
  have hS : Inside (fun _ => ∅ : History T m) (fun _ => ∅) := fun j => by simp [places]
  refine ⟨fun c => ∑ s, ρ.weight s * leaf F (ρ.tree s) (fun _ => ∅) c,fun c => sum_nonneg fun s _ =>
    mul_nonneg (ρ.nonneg s) (leaf_nonneg hF (ρ.legal s) _ c),?_,fun w hw lam hc c => ?_⟩
  · rw [sum_comm,← ρ.total]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum]
    refine mul_le_of_le_one_right (ρ.nonneg s) ((leaf_total hF (ρ.legal s) hS).trans ?_)
    exact prod_le_one (fun j _ => hF.nonneg _) fun j _ => hF.start
  · unfold emitted Rule.output
    rw [sampled_sum,mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [sampled_mul]
    have h1 := leaf_bound (T:=T) hF hw hc (ρ.legal s) hS c
    have h2 (x : Fin T → Ω) : fits (fun _ => ∅ : History T m) (fun j => B (x j)) = 1 := by
      unfold fits
      exact prod_eq_one fun j _ => if_pos fun e he => absurd he (notMem_empty e)
    simp only [h2,one_mul] at h1
    calc _ ≤ ρ.weight s * (lam^T * leaf F (ρ.tree s) (fun _ => ∅) c) :=
          mul_le_mul_of_nonneg_left h1 (ρ.nonneg s)
      _ = _ := by ring

#print axioms JointRanks.Rare.shared_lottery
end JointRanks.Rare
