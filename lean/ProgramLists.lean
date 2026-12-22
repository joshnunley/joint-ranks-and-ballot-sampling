import CoarseLists
import Mathlib.Logic.Equiv.Fintype

/-! Lists that name only the ranks in use. They extend to complete rankings with the same loads,
cost and return. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real JointRanks.Reading JointRanks.Rankings
variable {k n r K : ℕ} {μ : ℝ}

theorem later_wide (hn : k ≤ n) (f : Fin k → ℝ) (i : Fin k) :
    later f i = ∑ j ∈ range n, if i.val ≤ j then pad f j/((j:ℝ)+1) else 0 := by
  rw [later_pad]
  refine sum_subset (range_mono hn) fun j _ hj => ?_
  rw [pad_out f (not_lt.mp fun h => hj (mem_range.mpr h))]; simp

theorem later_same {f : Fin k → ℝ} {g : Fin n → ℝ} (h : ∀ j, pad f j = pad g j) {i : Fin k}
    {i' : Fin n} (hi : i.val = i'.val) : later f i = later g i' := by
  rw [later_wide (le_max_left k n),later_wide (le_max_right k n)]
  simp only [h,hi]

theorem later_out {f : Fin k → ℝ} {i : Fin k} (h : ∀ j, i.val ≤ j → pad f j = 0) :
    later f i = 0 := by
  rw [later_pad]
  refine sum_eq_zero fun j _ => ?_
  split
  · rw [h j ‹_›,zero_div]
  · rfl

theorem gain_wide (hn : k ≤ n) (f : Fin k → ℝ) :
    gain f = ∑ j ∈ range n, pad f j/((j:ℝ)+1) := by
  rw [gain_pad]
  refine sum_subset (range_mono hn) fun j _ hj => ?_
  rw [pad_out f (not_lt.mp fun h => hj (mem_range.mpr h)),zero_div]

theorem gain_same {f : Fin k → ℝ} {g : Fin n → ℝ} (h : ∀ j, pad f j = pad g j) :
    gain f = gain g := by
  rw [gain_wide (le_max_left k n),gain_wide (le_max_right k n)]
  simp only [h]

/-- Distinct names on some of the ranks extend to a complete ranking. -/
theorem exists_ranking {p : Fin k → Prop} (g : Fin k → Fin k)
    (h : ∀ i j, p i → p j → g i = g j → i = j) : ∃ B : Ballot k, ∀ i, p i → B i = g i := by
  classical
  let e : {i // p i} ≃ {c // ∃ i, p i ∧ g i = c} :=
    Equiv.ofBijective (fun i => ⟨g i,i,i.2,rfl⟩)
      ⟨fun i j hij => Subtype.ext (h _ _ i.2 j.2 (congrArg Subtype.val hij)),
        fun ⟨c,i,hi,hc⟩ => ⟨⟨i,hi⟩,Subtype.ext hc⟩⟩
  exact ⟨e.extendSubtype,fun i hi => e.extendSubtype_apply_of_mem i hi⟩

/-- Lists over any finite sets of lists and names give a possible mean return. -/
theorem coarse_build {V A : Type} [Fintype V] [Nonempty V] [Fintype A] [DecidableEq A]
    (f : V → Fin r → ℝ) (name : V → Fin r → A) (z : A → ℝ) (hf : ∀ v i, 0 ≤ f v i)
    (hK : ∀ v i, ∃ c : ℕ, f v i = c/K)
    (hne : ∀ v i j, 0 < later (f v) i → 0 < later (f v) j → name v i = name v j → i = j)
    (hz : ∀ a, 0 ≤ z a) (hfz : ∀ v i, 0 < later (f v) i → f v i ≤ z (name v i))
    (hload : ∀ a, ∑ v, ∑ i, (if name v i = a then later (f v) i else 0) ≤ 1)
    (hbudget : ∑ a, z a ≤ μ*Fintype.card V) :
    (∑ v, gain (f v))/Fintype.card V ∈ coarse r K μ := by
  classical
  let eA := Fintype.equivFin (A ⊕ Fin r)
  let eV := Fintype.equivFin V
  have hrk : r ≤ Fintype.card (A ⊕ Fin r) := by simp
  have hB (v : V) : ∃ B : Ballot (Fintype.card (A ⊕ Fin r)), ∀ i : Fin r, 0 < later (f v) i →
      B (i.castLE hrk) = eA (.inl (name v i)) := by
    obtain ⟨B,hB⟩ := exists_ranking (p:=fun x => ∃ h : x.val < r, 0 < later (f v) ⟨x,h⟩)
      (fun x => if h : x.val < r then eA (.inl (name v ⟨x,h⟩)) else x) (by
        rintro i j ⟨hi,hi'⟩ ⟨hj,hj'⟩ hij
        rw [dif_pos hi,dif_pos hj] at hij
        have := hne v _ _ hi' hj' (Sum.inl_injective (eA.injective hij))
        exact Fin.ext (by simpa using congrArg Fin.val this))
    refine ⟨B,fun i hi => ?_⟩
    rw [hB (i.castLE hrk) ⟨i.2,hi⟩]
    simp
  choose B hB using hB
  let s (v : V) (x : Fin (Fintype.card (A ⊕ Fin r))) : ℝ := pad (f v) x.val
  have hs (v) (j) : pad (s v) j = pad (f v) j := by
    by_cases h : j < Fintype.card (A ⊕ Fin r)
    · unfold pad; rw [dif_pos h]; rfl
    · rw [pad_out _ (not_lt.mp h),pad_out _ (hrk.trans (not_lt.mp h))]
  let z' : A ⊕ Fin r → ℝ := Sum.elim z fun _ => 0
  have hz' (a) : 0 ≤ z' a := by rcases a with a | a; exacts [hz a,le_rfl]
  have hs0 (v) (x) : 0 ≤ s v x := pad_nonneg (hf v) _
  have key (v) (x) (hx : 0 < later (s v) x) : ∃ i : Fin r, later (s v) x = later (f v) i ∧
      s v x = f v i ∧ eA.symm (B v x) = .inl (name v i) := by
    have hxr : x.val < r := by
      by_contra h
      exact hx.ne' (later_out fun j hj => by
        rw [hs]; exact pad_out _ ((not_lt.mp h).trans hj))
    have h1 : later (s v) x = later (f v) ⟨x,hxr⟩ := later_same (hs v) rfl
    refine ⟨⟨x,hxr⟩,h1,pad_at (f v) ⟨x,hxr⟩,?_⟩
    have := hB v ⟨x,hxr⟩ (h1 ▸ hx)
    calc _ = eA.symm (B v (Fin.castLE hrk ⟨x,hxr⟩)) := rfl
      _ = _ := by rw [this,Equiv.symm_apply_apply]
  have hpos (v) (i) : 0 ≤ later (f v) i := later_nonneg (hf v) i
  have hin (v : V) (a : A) :
      0 ≤ ∑ i, (if name v i = a then later (f v) i else 0) :=
    sum_nonneg fun i _ => by split; exacts [hpos v i,le_rfl]
  have hcol (v) (c) : later (s v) ((B v).symm c) ≤ Sum.elim (fun a =>
      ∑ i, (if name v i = a then later (f v) i else 0)) (fun _ : Fin r => 0) (eA.symm c) := by
    rcases (later_nonneg (hs0 v) ((B v).symm c)).eq_or_lt with h | h
    · rw [← h]; rcases eA.symm c with a | a; exacts [hin v a,le_rfl]
    · obtain ⟨i,h1,_,h3⟩ := key v _ h
      rw [Equiv.apply_symm_apply] at h3
      rw [h1,h3,Sum.elim_inl]
      refine le_trans (by rw [if_pos rfl]) (single_le_sum
        (f:=fun j => if name v j = name v i then later (f v) j else 0)
        (fun j _ => by split; exacts [hpos v j,le_rfl]) (mem_univ i))
  have hsz (v) (x) : s v x ≤ z' (eA.symm (B v x)) := by
    rcases (later_nonneg (hs0 v) x).eq_or_lt with h | h
    · refine le_trans (le_of_eq ?_) (hz' _)
      have h1 : s v x/((x.val:ℝ)+1) ≤ later (s v) x := by
        unfold later
        refine le_trans (by rw [if_pos le_rfl]) (single_le_sum
          (f:=fun j => if x ≤ j then s v j/((j.val:ℝ)+1) else 0)
          (fun j _ => by split; exacts [div_nonneg (hs0 v j) (by positivity),le_rfl])
          (mem_univ x))
      rw [← h] at h1
      have h2 : (0:ℝ) < (x.val:ℝ)+1 := by positivity
      rw [div_le_iff₀ h2,zero_mul] at h1
      exact le_antisymm h1 (hs0 v x)
    · obtain ⟨i,h1,h2,h3⟩ := key v x h
      rw [h2,h3]
      exact hfz v i (h1 ▸ h)
  refine ⟨_,Fintype.card V,fun w => B (eV.symm w),fun c => z' (eA.symm c),fun w => s (eV.symm w),
    Fintype.card_pos,⟨fun w x => hs0 _ x,fun w x => hsz _ x,fun c => hz' _,fun c => ?_,?_⟩,
    fun w x hx => pad_out _ hx,fun w x => ?_,?_⟩
  · rw [Equiv.sum_comp eV.symm fun v => later (s v) ((B v).symm c)]
    refine (sum_le_sum fun v _ => hcol v c).trans ?_
    rcases eA.symm c with a | a
    · simpa using hload a
    · simp
  · rw [Equiv.sum_comp eA.symm z',Fintype.sum_sum_type]
    simpa [z'] using hbudget
  · change ∃ c : ℕ, pad (f (eV.symm w)) x.val = c/K
    unfold pad; split
    · exact hK _ _
    · exact ⟨0,by simp⟩
  · rw [Equiv.sum_comp eV.symm fun v => gain (s v)]
    congr 1
    exact sum_congr rfl fun v _ => (gain_same (hs v)).symm

#print axioms JointRanks.Templates.coarse_build
end JointRanks.Templates
