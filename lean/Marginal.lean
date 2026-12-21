import Charge

/-! From the exact order reported by the election to every lower order.
A table consists of masses of simultaneous rank events. Inconsistent
assignments have zero mass because every ballot is a permutation. -/
noncomputable section
open Finset
namespace JointRanks
variable {Ω R C : Type*} [Fintype Ω] (b : Ω → R ≃ C) (p q : Ω → ℝ)

open Classical in
def exactTables (d : ℕ) : Prop :=
  ∀ S : Finset C, S.card = d → ∀ u : C → R,
    (∑ ω, if ∀ c ∈ S, (b ω).symm c = u c then p ω else 0) =
    (∑ ω, if ∀ c ∈ S, (b ω).symm c = u c then q ω else 0)

attribute [-instance] Fintype.decidableForallFintype in
open Classical in
theorem marginal [Fintype C] [Fintype R] {d : ℕ} (hd : d ≤ Fintype.card C)
    (h : exactTables b p q d) : sameTables b p q d := by
  intro S hs r
  obtain ⟨T,hst,ht⟩ := exists_superset_card_eq hs hd
  let lift (u : T → R) (c : C) := if hc : c ∈ T then u ⟨c,hc⟩ else r c
  let read (ω : Ω) (c : T) := (b ω).symm c.val
  let accept (u : T → R) := ∀ c ∈ S, lift u c = r c
  have test (ω : Ω) : accept (read ω) ↔ ∀ c ∈ S, (b ω).symm c = r c := by
    unfold accept
    exact forall_congr' (fun c => forall_congr' fun hc => by simp [lift,hst hc,read])
  have eqv (ω : Ω) (u : T → R) :
      (∀ c ∈ T, (b ω).symm c = lift u c) ↔ read ω = u := by
    constructor
    · intro H
      funext c
      simpa [read,lift,c.property] using H c.val c.property
    · rintro rfl c hc
      simp [lift,hc,read]
  have part (w : Ω → ℝ) :
      (∑ ω, if ∀ c ∈ S, (b ω).symm c = r c then w ω else 0) =
      ∑ u : T → R, if accept u then
        (∑ ω, if ∀ c ∈ T, (b ω).symm c = lift u c then w ω else 0) else 0 := by
    have factor (u : T → R) :
        (if accept u then
          (∑ ω, if ∀ c ∈ T, (b ω).symm c = lift u c then w ω else 0) else 0) =
        ∑ ω, if read ω = u then (if accept u then w ω else 0) else 0 := by
      by_cases hu : accept u
      · simp [hu,eqv]
      · simp [hu]
    conv_rhs =>
      arg 2
      ext u
      rw [factor]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    by_cases hu : accept (read ω)
    · rw [if_pos ((test ω).mp hu)]
      simp [hu]
    · rw [if_neg (mt (test ω).mpr hu)]
      simp [hu]
  refine (part p).trans (Eq.trans ?_ (part q).symm)
  · apply sum_congr rfl
    intro u _
    by_cases hu : accept u
    · simp only [if_pos hu]
      exact h T ht (lift u)
    · simp [hu]


#print axioms marginal
end JointRanks
