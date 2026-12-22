import Electorates
import ShiftTree
import DataCost

/-! Tables of order d determine what is seen on any d positions of independent draws.
So they are at least as useful as any number of draws. -/
noncomputable section
namespace JointRanks.Reading
open Finset JointRanks.Rare
variable {m d n T : ℕ}

/-- Electorates with equal tables give equal counts for all sets of at most d entries. -/
theorem seen_same (hd : d ≤ m) {P Q : Fin n → Ballot m} (h : Agree (tableStats m d) P Q)
    {E : Entries (Fin m)} (hE : (places E).card ≤ d) :
    (univ.filter fun v => matches_ E (P v)).card = (univ.filter fun v => matches_ E (Q v)).card := by
  classical
  by_cases hc : Consistent E
  swap
  · have h1 (P : Fin n → Ballot m) : (univ.filter fun v => matches_ E (P v)) = ∅ :=
      filter_eq_empty_iff.mpr fun v _ h => hc (matches_consistent h)
    rw [h1,h1]
  rw [hc.places_card,← hc.names_card] at hE
  have h1 : commonData P (fun _ => (1:ℝ)) Q (fun _ => 1) d := by
    intro S hS u
    have h2 := h _ ⟨S,u,hS,rfl⟩
    have h3 : ((∑ v, if ∀ c ∈ S, (P v).symm c = u c then 1 else 0 : ℤ):ℝ) =
        ((∑ v, if ∀ c ∈ S, (Q v).symm c = u c then 1 else 0 : ℤ):ℝ) := by
      refine congrArg _ (Eq.trans (sum_congr rfl fun v _ => ?_) (h2.trans (sum_congr rfl fun v _ => ?_)))
      · split <;> rename_i h <;> simp
      · split <;> rename_i h <;> simp
    push_cast at h3
    convert h3
  have h2 := marginal _ _ _ (by simpa using hd) (padded_tables _ _ _ _ h1)
  let u (c : Fin m) : Fin m := if h : ∃ i, (i,c) ∈ E then h.choose else c
  have hu {i c : Fin m} (hi : (i,c) ∈ E) : u c = i := by
    have h3 : ∃ i, (i,c) ∈ E := ⟨i,hi⟩
    have h4 : u c = h3.choose := dif_pos h3
    rw [h4]
    exact (Prod.mk.inj (hc.2 (mem_coe.mpr h3.choose_spec) (mem_coe.mpr hi) rfl)).1
  have h3 (G : Ballot m) : (∀ c ∈ names E, G.symm c = u c) ↔ matches_ E G := by
    constructor
    · rintro h ⟨i,c⟩ hi
      have h4 := h c (mem_names.mpr ⟨i,hi⟩)
      rw [hu hi] at h4
      change G i = c
      rw [← h4,Equiv.apply_symm_apply]
    · intro h c hc'
      obtain ⟨i,hi⟩ := mem_names.mp hc'
      rw [hu hi]
      have : G i = c := h _ hi
      rw [← this,Equiv.symm_apply_apply]
  have h4 := h2 (names E) hE u
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at h4
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,ite_self,sum_const_zero,add_zero,zero_add,h3,
    sum_boole] at h4
  exact_mod_cast h4

/-- Counts of entries on all sets of at most d places determine the tables. -/
theorem same_tables {P Q : Fin n → Ballot m} (h : ∀ E : Entries (Fin m), E.card ≤ d →
    (univ.filter fun v => matches_ E (P v)).card = (univ.filter fun v => matches_ E (Q v)).card) :
    Agree (tableStats m d) P Q := by
  classical
  rintro _ ⟨S,u,hS,rfl⟩
  have h1 (G : Ballot m) : (∀ c ∈ S, G.symm c = u c) ↔ matches_ (S.image fun c => (u c,c)) G := by
    unfold matches_
    simp only [mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
    refine forall_congr' fun c => forall_congr' fun _ => ?_
    rw [Equiv.symm_apply_eq]
    exact eq_comm
  have h2 := h (S.image fun c => (u c,c)) (card_image_le.trans hS.le)
  simp only [h1,sum_boole]
  exact_mod_cast h2

/-- Tables are at least as useful as any number of draws. -/
theorem table_draws (hm : 0 < m) (hd : d ≤ m) (T : ℕ) : tableCost m d ≤ drawCost m T d := by
  classical
  refine csInf_le_csInf (data_below _) ⟨_,uniform_factor hm fun _ => by simp⟩ fun F hF =>
    ⟨hF.1,fun n hn => ?_⟩
  obtain ⟨ρ,hρ⟩ := hF.2 n hn
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hq (P : Fin n → Ballot m) := emitted_lottery (fun _ => by positivity) (uniform_total hn) ρ P
  refine ⟨fun P => emitted (fun _ => (1:ℝ)/n) ρ P,hq,fun P Q hPQ => ?_,fun P u hu a => ?_⟩
  swap
  · dsimp only
    rw [← earned_emitted]
    exact hρ P u hu a
  let B : Fin n ⊕ Fin n → Ballot m := Sum.elim P Q
  let w₁ : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 1/n) fun _ => 0
  let w₂ : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ => 0) fun _ => 1/n
  have r1 : Realizes (Sum.inl : Fin n → Fin n ⊕ Fin n) w₁ := by
    rintro (i | i) <;> simp [w₁,filter_eq']
  have r2 : Realizes (Sum.inr : Fin n → Fin n ⊕ Fin n) w₂ := by
    rintro (i | i) <;> simp [w₂,filter_eq']
  have e1 (c) : emitted (fun _ => (1:ℝ)/n) ρ P c = emitted w₁ ρ B c :=
    r1.sampled fun x => ρ.output (fun j => B (x j)) c
  have e2 (c) : emitted (fun _ => (1:ℝ)/n) ρ Q c = emitted w₂ ρ B c :=
    r2.sampled fun x => ρ.output (fun j => B (x j)) c
  have p1 : ∀ ω, 0 ≤ w₁ ω := by rintro (i | i) <;> simp [w₁]
  have p2 : ∀ ω, 0 ≤ w₂ ω := by rintro (i | i) <;> simp [w₂]
  have s1 : ∑ ω, w₁ ω = 1 := by simp [w₁,hn'.ne']
  have h0 (P : Fin n → Ballot m) (E : Entries (Fin m)) :
      ∑ v, (1:ℝ)/n*(if matches_ E (P v) then 1 else 0) =
        (univ.filter fun v => matches_ E (P v)).card/n := by
    rw [← mul_sum,sum_boole]; ring
  have h1 (E : Entries (Fin m)) : hit w₁ B E = (univ.filter fun v => matches_ E (P v)).card/n := by
    unfold hit
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (·+·) (h0 P E) (sum_eq_zero fun v _ => zero_mul _)).trans (add_zero _)
  have h2 (E : Entries (Fin m)) : hit w₂ B E = (univ.filter fun v => matches_ E (Q v)).card/n := by
    unfold hit
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (·+·) (sum_eq_zero fun v _ => zero_mul _) (h0 Q E)).trans (zero_add _)
  obtain ⟨q,hq0,hq1,hqe⟩ := shared_lottery (T:=T) (hit_falls (d:=d) p1 s1 B) B ρ
  have g1 := hqe w₁ p1 1 fun E _ => (one_mul _).ge
  have g2 := hqe w₂ p2 1 fun E hE => by rw [one_mul,h1,h2,seen_same hd hPQ hE]
  simp only [one_pow,one_mul,← e1,← e2] at g1 g2
  have h3 {f : Fin m → ℝ} (hf : lottery f) (h : ∀ c, f c ≤ q c) : f = q := by
    have h4 : ∑ c, f c = ∑ c, q c := le_antisymm (sum_le_sum fun c _ => h c) (hq1.trans hf.2.ge)
    funext c
    exact (sum_eq_sum_iff_of_le fun c _ => h c).mp h4 c (mem_univ c)
  exact (h3 (hq P) g1).trans (h3 (hq Q) g2).symm

#print axioms JointRanks.Reading.seen_same
#print axioms JointRanks.Reading.same_tables
#print axioms JointRanks.Reading.table_draws
end JointRanks.Reading
