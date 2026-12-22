import ProbeFair

/-! The complete rule for the first and the deep ranks. Pilot draws choose the
set S. The other draws update the vector with the charges for S. -/
noncomputable section
namespace JointRanks

theorem climb_map {Ω Ω' A : Type} [Fintype A] [Nonempty A] {Z : (A → ℝ) → Ω → A → ℝ} (g : Ω' → Ω)
    {η l : ℝ} (t : ℕ) (q : A → ℝ) (s : ℕ → Ω') :
    climb (fun y ω => Z y (g ω)) η l t q s = climb Z η l t q (fun k => g (s k)) := by
  induction t generalizing q s with
  | zero => rfl
  | succ t ih => funext i; rw [climb,climb,ih]

namespace Degree.Plan
open Finset Real JointRanks.Reading
variable {m : ℕ} [NeZero m] (D : Plan m) {v : ℕ}

abbrev Record := Ballot m × D.Step
instance : Nonempty D.Record := ⟨(1,Classical.arbitrary _)⟩

/-- Names seen in the sampled positions of the first K draws. -/
def seen (K : ℕ) (s : ℕ → D.Record) : Finset (Fin m) :=
  (range K).biUnion fun k => (s k).2.2.1.1.image (s k).1

/-- Lottery after K pilot draws and U updates. -/
def play (v K U : ℕ) (η l : ℝ) (s : ℕ → D.Record) (c : Fin m) : ℝ :=
  climb (fun y ω => D.estimate v (D.seen K s) y ω.1 ω.2) η l U (fun _ => 0) (fun k => s (K+k)) c/(U*l)

theorem play_lottery {K U : ℕ} {η l : ℝ} (hl : 0 < l) (hU : 0 < U) (s : ℕ → D.Record) :
    Reading.lottery (D.play v K U η l s) := by
  have : Nonempty (Fin m) := ⟨0⟩
  have hU' : (0:ℝ) < U := Nat.cast_pos.mpr hU
  obtain ⟨h0,h1⟩ := climb_mass (Z:=fun y (ω : D.Record) => D.estimate v (D.seen K s) y ω.1 ω.2)
    (η:=η) hl U (fun _ => 0) (fun k => s (K+k))
  refine ⟨fun c => div_nonneg (h0 c) (by positivity),?_⟩
  unfold play
  rw [← sum_div,h1,div_self (by positivity)]

theorem play_reads {K U : ℕ} {η l : ℝ} {s s' : ℕ → D.Record}
    (h : ∀ k < K+U, (s k).2 = (s' k).2 ∧ ∀ r ∈ D.asked (s k).2, (s k).1 r = (s' k).1 r) :
    D.play v K U η l s = D.play v K U η l s' := by
  have h1 : D.seen K s = D.seen K s' := by
    unfold seen
    refine biUnion_congr rfl fun k hk => ?_
    obtain ⟨e,h2⟩ := h k (by have := mem_range.mp hk; omega)
    rw [← e]
    exact image_congr fun r hr => h2 r (mem_union_left _ (mem_union_right _ hr))
  funext c
  unfold play
  rw [h1]
  have : Nonempty (Fin m) := ⟨0⟩
  refine congrArg (· / (U*l)) (congrFun (climb_congr U _ _ _ fun k hk y => ?_) c)
  obtain ⟨e,h2⟩ := h (K+k) (by omega)
  rw [← e]
  exact D.estimate_reads h2 y

variable {N : ℕ}

/-- A draw of a voter shown as a ballot. -/
def shown (P : Fin N → Ballot m) (z : Fin N × D.Step) : D.Record := (P z.1,z.2)

/-- Chance that a position is sampled in one draw. -/
def visit (r : Fin m) : ℝ := ∑ i, if r ∈ D.block i then (D.u:ℝ)/(D.b*D.size i) else 0

theorem visit_mean (r : Fin m) : ∑ ω, D.stepW ω * (if r ∈ ω.2.1.1 then 1 else 0) = D.visit r := by
  have h := D.step_mean ∅ 1 r fun _ _ => 1
  rw [h]
  unfold visit
  simp only [mul_one,chance_sum]

omit [NeZero m] in
theorem visit_nonneg (r : Fin m) : 0 ≤ D.visit r :=
  sum_nonneg fun i _ => by split <;> positivity

theorem visit_le_one (r : Fin m) : D.visit r ≤ 1 := by
  rw [← visit_mean]
  refine (sum_le_sum fun ω _ => mul_le_of_le_one_right (D.stepW_nonneg ω) ?_).trans_eq D.step_total
  split <;> norm_num

omit [NeZero m] in
theorem visit_total : ∑ r, D.visit r = D.u := by
  have hb : (0:ℝ) < D.b := Nat.cast_pos.mpr D.some
  unfold visit
  rw [sum_comm]
  have h (i : Fin D.b) : ∑ r, (if r ∈ D.block i then (D.u:ℝ)/(D.b*D.size i) else 0) = D.u/D.b := by
    have hs : (0:ℝ) < D.size i := Nat.cast_pos.mpr (D.size_pos i)
    rw [sum_ite_mem,univ_inter,sum_const,D.block_card,nsmul_eq_mul]
    field_simp
  simp only [h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

omit [NeZero m] in
/-- A deep position is sampled at least in proportion to its utility. -/
theorem visit_low {B : Ballot m} {u : Fin m → ℝ} (hu : agrees B u) (a : Fin m) :
    (D.u:ℝ)/D.b * (if D.cut 0 ≤ (B.symm a).val ∧ (B.symm a).val < D.cut D.b then u a else 0) ≤
      D.visit (B.symm a) := by
  have hb : (0:ℝ) < D.b := Nat.cast_pos.mpr D.some
  split
  · rename_i h
    obtain ⟨i,hi⟩ := D.block_exists h.1 h.2
    unfold visit
    rw [D.block_at hi]
    have hs : (0:ℝ) < D.size i := Nat.cast_pos.mpr (D.size_pos i)
    have h1 : (D.size i:ℝ) ≤ ((B.symm a).val:ℝ)+1 := by
      have : D.size i ≤ (B.symm a).val := (D.size_le i).trans (D.mem_block.mp hi).1
      have : (D.size i:ℝ) ≤ (B.symm a).val := Nat.cast_le.mpr this
      linarith
    have h2 := (utility_le hu a).trans (one_div_le_one_div_of_le hs h1)
    calc _ ≤ (D.u:ℝ)/D.b*(1/D.size i) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp
  · rw [mul_zero]; exact D.visit_nonneg _

/-- Mean deep utility of a name. -/
def deepPart (P : Fin N → Ballot m) (u : Fin N → Fin m → ℝ) (a : Fin m) : ℝ :=
  (∑ i, if D.cut 0 ≤ ((P i).symm a).val ∧ ((P i).symm a).val < D.cut D.b then u i a else 0)/N

theorem power_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) {K : ℕ} (hK : 0 < K) : x*(1-x)^K ≤ 1/K := by
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have h2 := one_add_mul_le_pow (a:=x) (by linarith) K
  have h3 : ((1-x)*(1+x))^K ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  rw [mul_pow] at h3
  have h4 : 0 ≤ (1-x)^K := pow_nonneg (by linarith) K
  have h5 : (1-x)^K*(1+K*x) ≤ 1 := (mul_le_mul_of_nonneg_left h2 h4).trans h3
  rw [le_div_iff₀ hK']
  nlinarith

/-- Deep utility missed by the pilot. -/
theorem missed_deep (hN : 0 < N) {P : Fin N → Ballot m} {u : Fin N → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) {K : ℕ} (hK : 0 < K) (a : Fin m) [Nonempty (Fin N)] :
    draws (D.drawW N) K (fun s => if a ∈ D.seen K (fun k => D.shown P (s k)) then 0
      else D.deepPart P u a) ≤ D.b/(D.u*K) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hb : (0:ℝ) < D.b := Nat.cast_pos.mpr D.some
  have hu0 : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  let g (z : Fin N × D.Step) : ℝ := if (P z.1).symm a ∈ z.2.2.1.1 then 1 else 0
  set x := ∑ z, D.drawW N z * g z with hx
  have ex : x = (∑ i, D.visit ((P i).symm a))/N := by
    rw [hx,D.drawW_mean g]
    simp only [g,D.visit_mean]
  have hx0 : 0 ≤ x := by rw [ex]; exact div_nonneg (sum_nonneg fun i _ => D.visit_nonneg _) hN'.le
  have hx1 : x ≤ 1 := by
    rw [ex,div_le_one hN']
    refine (sum_le_sum fun i _ => D.visit_le_one _).trans_eq (by simp)
  have h1 : (D.u:ℝ)/D.b*D.deepPart P u a ≤ x := by
    rw [ex]
    unfold deepPart
    rw [← mul_div_assoc,mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => D.visit_low (hu i) a) hN'.le
  have h2 (s : ℕ → Fin N × D.Step) : (if a ∈ D.seen K (fun k => D.shown P (s k)) then 0
      else D.deepPart P u a) = D.deepPart P u a * ∏ k ∈ range K, (1-g (s k)) := by
    by_cases h : a ∈ D.seen K (fun k => D.shown P (s k))
    · rw [if_pos h]
      unfold seen shown at h
      simp only [mem_biUnion,mem_image] at h
      obtain ⟨k,hk,r,hr,he⟩ := h
      have hg : g (s k) = 1 := if_pos (by rw [← he,Equiv.symm_apply_apply]; exact hr)
      rw [prod_eq_zero hk (by rw [hg,sub_self]),mul_zero]
    · rw [if_neg h,prod_eq_one,mul_one]
      intro k hk
      have : g (s k) = 0 := if_neg fun hr => h (mem_biUnion.mpr ⟨k,hk,mem_image.mpr
        ⟨_,hr,Equiv.apply_symm_apply _ _⟩⟩)
      rw [this,sub_zero]
  simp only [h2]
  rw [draws_scale,draws_prod K fun z => 1-g z]
  have h3 : ∑ z, D.drawW N z * (1-g z) = 1-x := by
    simp only [mul_sub,mul_one,sum_sub_distrib,D.drawW_total hN]; rfl
  rw [h3]
  have h4 : D.deepPart P u a ≤ D.b/D.u*x := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ D.b/D.u)
    refine le_trans (le_of_eq ?_) this
    field_simp
  calc _ ≤ D.b/D.u*x*(1-x)^K := mul_le_mul_of_nonneg_right h4 (pow_nonneg (by linarith) K)
    _ = D.b/D.u*(x*(1-x)^K) := by ring
    _ ≤ D.b/D.u*(1/K) := mul_le_mul_of_nonneg_left (power_bound hx0 hx1 hK) (by positivity)
    _ = _ := by field_simp

/-- Welfare of the names seen by the pilot. -/
theorem seen_welfare (hN : 0 < N) {P : Fin N → Ballot m} {u : Fin N → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) (K : ℕ) [Nonempty (Fin N)] :
    draws (D.drawW N) K (fun s => ∑ c ∈ D.seen K (fun k => D.shown P (s k)), welfare u c) ≤
      K*(∑ c, (∑ i, D.visit ((P i).symm c))/N*welfare u c) := by
  let g (z : Fin N × D.Step) : ℝ := ∑ r ∈ z.2.2.1.1, welfare u (P z.1 r)
  have h1 (s : ℕ → Fin N × D.Step) : ∑ c ∈ D.seen K (fun k => D.shown P (s k)), welfare u c ≤
      ∑ k ∈ range K, g (s k) := by
    unfold seen shown
    have h : ∀ K' : ℕ, ∑ c ∈ (range K').biUnion (fun k => (s k).2.2.1.1.image (P (s k).1)),
        welfare u c ≤ ∑ k ∈ range K', g (s k) := by
      intro K'
      induction K' with
      | zero => simp
      | succ K' ih =>
        rw [range_add_one,biUnion_insert,sum_insert (by simp)]
        have h2 := sum_union_inter (s₁:=(s K').2.2.1.1.image (P (s K').1))
          (s₂:=(range K').biUnion fun k => (s k).2.2.1.1.image (P (s k).1)) (f:=welfare u)
        have h3 : 0 ≤ ∑ c ∈ (s K').2.2.1.1.image (P (s K').1) ∩
            (range K').biUnion (fun k => (s k).2.2.1.1.image (P (s k).1)), welfare u c :=
          sum_nonneg fun c _ => welfare_nonneg hu c
        have h4 : ∑ c ∈ (s K').2.2.1.1.image (P (s K').1), welfare u c = g (s K') :=
          sum_image fun _ _ _ _ h => (P (s K').1).injective h
        linarith
    exact h K
  refine (draws_mono D.drawW_nonneg K h1).trans_eq ?_
  rw [draws_total (D.drawW_total hN) K g,D.drawW_mean g]
  congr 1
  have h5 (i : Fin N) : ∑ ω, D.stepW ω * g (i,ω) = ∑ c, D.visit ((P i).symm c)*welfare u c := by
    rw [← Equiv.sum_comp (P i) fun c => D.visit ((P i).symm c)*welfare u c]
    simp only [Equiv.symm_apply_apply,← D.visit_mean,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    simp only [g]
    rw [mul_sum]
    simp only [mul_ite,mul_one,mul_zero,ite_mul,zero_mul,sum_ite_mem,univ_inter]
  simp only [h5]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_mul]; ring

#print axioms JointRanks.Degree.Plan.play_reads
#print axioms JointRanks.Degree.Plan.missed_deep
#print axioms JointRanks.Degree.Plan.seen_welfare
end Degree.Plan
end JointRanks
