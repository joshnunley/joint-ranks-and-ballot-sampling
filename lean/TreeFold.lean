import RareDraws

/-! Adaptive reading. The history of a reading procedure records, for each draw,
the pool names seen and their places. `fold` adds a function of the history and
the final lottery over all leaves. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L h o T : ℕ}

abbrev History (T L : ℕ) := Fin T → Entries (Fin L)

def grow (S : History T L) (j : Fin T) (i c : Fin L) : History T L :=
  Function.update S j (insert (i,c) (S j))

def fold (hh : h ≤ L) (Φ : History T L → (Fin (L+o) → ℝ) → ℝ) :
    Tree T (L+o) → History T L → ℝ
  | .stop q, S => Φ S q
  | .ask j r t, S => match (spots hh).symm r with
    | .inl i => ∑ c, fold hh Φ (t (poolName o c)) (grow S j i c)
    | .inr b => fold hh Φ (t (outName L b)) S

/-- The history when the draws are x. -/
def trace (hh : h ≤ L) (x : Fin T → Perm (Fin L)) : Tree T (L+o) → History T L → History T L
  | .stop _, S => S
  | .ask j r t, S => match (spots hh).symm r with
    | .inl i => trace hh x (t (poolName o (x j i))) (grow S j i (x j i))
    | .inr b => trace hh x (t (outName L b)) S

/-- The places in the history are among the requested positions. -/
def Within (hh : h ≤ L) (S : History T L) (R : Asked T (L+o)) : Prop :=
  ∀ j, ∀ e ∈ S j, spots hh (.inl e.1) ∈ R j

theorem within_empty (hh : h ≤ L) :
    Within (o:=o) hh (fun _ => ∅ : History T L) (fun _ => ∅) := fun _ e he => absurd he (notMem_empty e)

theorem within_grow {hh : h ≤ L} {S : History T L} {R : Asked T (L+o)} (hS : Within hh S R)
    (j : Fin T) (i c : Fin L) :
    Within hh (grow S j i c) (Function.update R j (insert (spots hh (.inl i)) (R j))) := by
  intro k e he
  by_cases hk : k = j
  · subst hk
    simp only [grow,Function.update_self] at he ⊢
    rcases mem_insert.mp he with e1 | e1
    · rw [e1]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (hS _ e e1)
  · simp only [grow,Function.update_of_ne hk] at he ⊢
    exact hS _ e he

theorem within_mono {hh : h ≤ L} {S : History T L} {R R' : Asked T (L+o)} (hS : Within hh S R)
    (hR : ∀ j, R j ⊆ R' j) : Within hh S R' := fun j e he => hR j (hS j e he)

theorem update_grows (R : Asked T (L+o)) (j : Fin T) (r : Fin (L+o)) (k : Fin T) :
    R k ⊆ Function.update R j (insert r (R j)) k := by
  by_cases hk : k = j
  · subst hk; rw [Function.update_self]; exact subset_insert _ _
  · rw [Function.update_of_ne hk]

/-- A reading limit that is kept by reading less. -/
def Closed {m : ℕ} (limit : Asked T m → Prop) : Prop :=
  ∀ R R', (∀ j, R j ⊆ R' j) → limit R' → limit R

theorem legal_limit {m : ℕ} (hm : 0 < m) {limit : Asked T m → Prop} (hc : Closed limit)
    (t : Tree T m) (R : Asked T m) (ht : t.legal limit R) : limit R := by
  induction t generalizing R with
  | stop q => exact ht.1
  | ask j r t ih =>
    refine hc _ _ (fun k => ?_) (ih ⟨0,hm⟩ _ (ht ⟨0,hm⟩))
    by_cases hk : k = j
    · subst hk; rw [Function.update_self]; exact subset_insert _ _
    · rw [Function.update_of_ne hk]

theorem closed_perDraw {m : ℕ} (d : ℕ) : Closed (T:=T) (m:=m) (perDraw d) :=
  fun _ _ h hR j => (card_le_card (h j)).trans (hR j)

theorem closed_altogether {m : ℕ} (N : ℕ) : Closed (T:=T) (m:=m) (altogether N) :=
  fun _ _ h hR => (sum_le_sum fun j _ => card_le_card (h j)).trans hR

variable {hh : h ≤ L} {limit : Asked T (L+o) → Prop}

/-- Leafwise comparison. -/
theorem fold_mono {Φ Ψ : History T L → (Fin (L+o) → ℝ) → ℝ}
    (hΦ : ∀ R S q, Within hh S R → limit R → Reading.lottery q → Φ S q ≤ Ψ S q)
    (t : Tree T (L+o)) (R : Asked T (L+o)) (S : History T L) (ht : t.legal limit R)
    (hS : Within hh S R) : fold hh Φ t S ≤ fold hh Ψ t S := by
  induction t generalizing R S with
  | stop q => exact hΦ R S q hS ht.1 ht.2
  | ask j r t ih =>
    unfold fold
    rcases hr : (spots hh).symm r with i | b
    · dsimp only
      refine sum_le_sum fun c _ => ih _ _ _ (ht _) ?_
      have := within_grow hS j i c
      rwa [← hr,Equiv.apply_symm_apply] at this
    · exact ih _ _ _ (ht _) (within_mono hS (update_grows R j r))

theorem fold_sum {I : Type} (s : Finset I) (Φ : I → History T L → (Fin (L+o) → ℝ) → ℝ)
    (t : Tree T (L+o)) (S : History T L) :
    fold hh (fun S q => ∑ i ∈ s, Φ i S q) t S = ∑ i ∈ s, fold hh (Φ i) t S := by
  induction t generalizing S with
  | stop q => rfl
  | ask j r t ih =>
    unfold fold
    rcases (spots hh).symm r with i | b
    · dsimp only
      simp only [ih]
      exact sum_comm
    · exact ih _ _

theorem fold_mul (a : ℝ) (Φ : History T L → (Fin (L+o) → ℝ) → ℝ)
    (t : Tree T (L+o)) (S : History T L) :
    fold hh (fun S q => a * Φ S q) t S = a * fold hh Φ t S := by
  induction t generalizing S with
  | stop q => rfl
  | ask j r t ih =>
    unfold fold
    rcases (spots hh).symm r with i | b
    · dsimp only
      simp only [ih,mul_sum]
    · exact ih _ _

theorem fold_add (Φ Ψ : History T L → (Fin (L+o) → ℝ) → ℝ)
    (t : Tree T (L+o)) (S : History T L) :
    fold hh (fun S q => Φ S q + Ψ S q) t S = fold hh Φ t S + fold hh Ψ t S := by
  induction t generalizing S with
  | stop q => rfl
  | ask j r t ih =>
    unfold fold
    rcases (spots hh).symm r with i | b
    · dsimp only
      simp only [ih,sum_add_distrib]
    · exact ih _ _

theorem fold_nonneg {Φ : History T L → (Fin (L+o) → ℝ) → ℝ}
    (hΦ : ∀ R S q, Within hh S R → limit R → Reading.lottery q → 0 ≤ Φ S q)
    (t : Tree T (L+o)) (R : Asked T (L+o)) (S : History T L) (ht : t.legal limit R)
    (hS : Within hh S R) : 0 ≤ fold hh Φ t S := by
  have h1 := fold_mono (Φ:=fun S q => (0:ℝ) * Φ S q) (Ψ:=Φ)
    (fun R S q a b c => by rw [zero_mul]; exact hΦ R S q a b c) t R S ht hS
  rwa [fold_mul,zero_mul] at h1

/-- A bound that cannot increase along a read bounds the total over all leaves. -/
theorem fold_super (_hL : 0 < L) (hc : Closed limit) {Φ : History T L → (Fin (L+o) → ℝ) → ℝ}
    {U : History T L → ℝ}
    (hstop : ∀ R S q, Within hh S R → limit R → Reading.lottery q → Φ S q ≤ U S)
    (hstep : ∀ R S j i, Within hh S R →
      limit (Function.update R j (insert (spots hh (.inl i)) (R j))) →
      ∑ c, U (grow S j i c) ≤ U S)
    (t : Tree T (L+o)) (R : Asked T (L+o)) (S : History T L) (ht : t.legal limit R)
    (hS : Within hh S R) : fold hh Φ t S ≤ U S := by
  induction t generalizing R S with
  | stop q => exact hstop R S q hS ht.1 ht.2
  | ask j r t ih =>
    unfold fold
    rcases hr : (spots hh).symm r with i | b
    · dsimp only
      have hr' : r = spots hh (.inl i) := (Equiv.symm_apply_eq _).mp hr
      rw [hr'] at ht
      refine (sum_le_sum fun c _ => ih _ _ _ (ht _) (within_grow hS j i c)).trans ?_
      exact hstep R S j i hS (legal_limit (by omega) hc _ _ (ht ⟨0,by omega⟩))
    · exact ih _ _ _ (ht _) (within_mono hS (update_grows R j r))

def chance (ρ : Perm (Fin L) → ℝ) (E : Entries (Fin L)) : ℝ :=
  ∑ G, ρ G * if matches_ E G then 1 else 0

def fits (S : History T L) (x : Fin T → Perm (Fin L)) : ℝ :=
  ∏ j, if matches_ (S j) (x j) then 1 else 0

theorem fits_split (S : History T L) (x : Fin T → Perm (Fin L)) (j : Fin T) (i : Fin L)
    (f : Fin L → ℝ) : fits S x * f (x j i) = ∑ c, fits (grow S j i c) x * f c := by
  have h1 (c : Fin L) : fits (grow S j i c) x = if x j i = c then fits S x else 0 := by
    unfold fits
    rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase univ
      (fun j => if matches_ (S j) (x j) then (1:ℝ) else 0) (mem_univ j)]
    have h2 : ∏ k ∈ univ.erase j, (if matches_ (grow S j i c k) (x k) then (1:ℝ) else 0) =
        ∏ k ∈ univ.erase j, if matches_ (S k) (x k) then 1 else 0 := by
      refine prod_congr rfl fun k hk => ?_
      rw [grow,Function.update_of_ne (mem_erase.mp hk).1]
    rw [h2,grow,Function.update_self]
    simp only [matches_insert]
    by_cases hc : x j i = c <;> simp [hc]
  simp only [h1,ite_mul,zero_mul]
  simp

/-- Averages over the draws are sums over the leaves. -/
theorem process (ρ : Perm (Fin L) → ℝ) (Φ : History T L → (Fin (L+o) → ℝ) → ℝ)
    (t : Tree T (L+o)) (S : History T L) :
    sampled ρ (fun x => fits S x * Φ (trace hh x t S) (t.run fun j => ballot hh (x j))) =
      fold hh (fun S q => (∏ j, chance ρ (S j)) * Φ S q) t S := by
  induction t generalizing S with
  | stop q =>
    simp only [trace,Tree.run,fold]
    have h1 := sampled_prod (p:=ρ) (fun (j : Fin T) G => if matches_ (S j) G then (1:ℝ) else 0)
    unfold chance
    rw [← h1]
    unfold fits
    rw [← sampled_mul_right]
  | ask j r t ih =>
    unfold fold
    rcases hr : (spots hh).symm r with i | b
    · dsimp only
      simp only [← ih]
      rw [← sampled_sum]
      refine congrArg _ (funext fun x => ?_)
      have hr' : r = spots hh (.inl i) := (Equiv.symm_apply_eq _).mp hr
      have h1 := fits_split S x j i fun c => Φ (trace hh x (t (poolName o c)) (grow S j i c))
        ((t (poolName o c)).run fun j => ballot hh (x j))
      rw [← h1]
      simp only [trace,Tree.run,hr]
      rw [hr',ballot_spot]
    · dsimp only
      rw [← ih]
      refine congrArg _ (funext fun x => ?_)
      have hr' : r = spots hh (.inr b) := (Equiv.symm_apply_eq _).mp hr
      simp only [trace,Tree.run,hr]
      rw [hr',ballot_mid]

/-- The final history agrees with the draws. -/
theorem trace_matches (x : Fin T → Perm (Fin L)) (t : Tree T (L+o)) (S : History T L)
    (hS : ∀ j, matches_ (S j) (x j)) (j : Fin T) : matches_ (trace hh x t S j) (x j) := by
  induction t generalizing S with
  | stop q => exact hS j
  | ask k r t ih =>
    unfold trace
    rcases (spots hh).symm r with i | b
    · refine ih _ _ fun l => ?_
      by_cases hl : l = k
      · subst hl
        rw [grow,Function.update_self]
        exact matches_insert.mpr ⟨rfl,hS _⟩
      · rw [grow,Function.update_of_ne hl]; exact hS l
    · exact ih _ _ hS

#print axioms JointRanks.Rare.process
#print axioms JointRanks.Rare.fold_super
end JointRanks.Rare
