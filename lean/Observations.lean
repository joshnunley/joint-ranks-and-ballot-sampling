import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

/-! What the joint rank tables disclose. A ballot maps ranks to names.
A table fixes ranks of a subset of names. Positions can be repeated, and
the recorded tuples need not be injective. -/
noncomputable section
open Finset
namespace JointRanks
variable {Ω R C : Type*} [Fintype Ω] (b : Ω → R ≃ C) (p q : Ω → ℝ)

open Classical in
def sameTables (d : ℕ) : Prop :=
  ∀ S : Finset C, S.card ≤ d → ∀ u : C → R,
    (∑ ω, if ∀ c ∈ S, (b ω).symm c = u c then p ω else 0) =
    (∑ ω, if ∀ c ∈ S, (b ω).symm c = u c then q ω else 0)

open Classical in
theorem tuple_mass {d : ℕ} (h : sameTables b p q d)
    {I : Type*} [Fintype I] (hi : Fintype.card I ≤ d) (r : I → R) (g : I → C) :
    (∑ ω, if (b ω) ∘ r = g then p ω else 0) =
    (∑ ω, if (b ω) ∘ r = g then q ω else 0) := by
  by_cases hex : ∃ ω, (b ω) ∘ r = g
  · obtain ⟨a,rfl⟩ := hex
    let S := univ.image ((b a) ∘ r)
    have hs : S.card ≤ d := card_image_le.trans (by simpa using hi)
    have iffS (ω : Ω) : (b ω) ∘ r = (b a) ∘ r ↔
        ∀ c ∈ S, (b ω).symm c = (b a).symm c := by
      constructor
      · intro he c hc
        obtain ⟨i,_,rfl⟩ := mem_image.mp hc
        have eq : b ω (r i) = b a (r i) := congrFun he i
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
        rw [← eq, Equiv.symm_apply_apply]
      · intro he
        funext i
        have hh := he _ (mem_image_of_mem _ (mem_univ i))
        simp only [Function.comp_apply, Equiv.symm_apply_apply] at hh
        apply (b ω).symm.injective
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hh.symm
    simp_rw [iffS]
    exact h S hs (b a).symm
  · push Not at hex
    simp [hex]

theorem observable [Fintype C] {d : ℕ} (h : sameTables b p q d)
    {I : Type*} [Fintype I] (hi : Fintype.card I ≤ d) (r : I → R) (F : (I → C) → ℝ) :
    (∑ ω, p ω * F ((b ω) ∘ r)) = ∑ ω, q ω * F ((b ω) ∘ r) := by
  classical
  have expand (w : Ω → ℝ) : (∑ ω, w ω * F ((b ω) ∘ r)) =
      ∑ g : I → C, (∑ ω, if (b ω) ∘ r = g then w ω else 0) * F g := by
    simp_rw [sum_mul]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro ω _
    simp [ite_mul]
  rw [expand p,expand q]
  exact sum_congr rfl fun g _ => congrArg (· * F g) (tuple_mass b p q h hi r g)

#print axioms tuple_mass
#print axioms observable
end JointRanks
