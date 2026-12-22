import ProbeFair
import KernelPair

/-! Estimates at the deep ranks of one ballot from one draw. A name counts itself among the
probes, so its share of the probed positions is positive. -/
noncomputable section
namespace JointRanks.Degree.Plan
open Finset Real JointRanks.Reading
variable {m : ℕ} [NeZero m] (D : Plan m) (S : Finset (Fin m)) (B : Ballot m)

/-- Mean over one update of a function of the probes up to and including a sampled position. -/
theorem step_mean_self (r : Fin m) (g : Fin D.b → ℕ → ℝ) :
    ∑ ω : D.Step, D.stepW ω * (if r ∈ ω.2.1.1 then g ω.1 (found S B (r.val+1) ω.2.2) else 0) =
      ∑ i, if r ∈ D.block i then D.u/((D.b:ℝ)*D.size i) *
        ∑ c ∈ range (D.n+1), chance D.n (count (member S B) (r.val+1)/(D.cut (i.val+1):ℝ)) c * g i c
      else 0 := by
  rw [D.step_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hr : r ∈ D.block i
  · have h1 := (D.mem_block.mp hr).2
    have h2 : ∑ f : Fin D.n → Fin (D.cut (i.val+1)), 1/(D.cut (i.val+1):ℝ)^D.n *
        g i (found S B (r.val+1) f) = ∑ c ∈ range (D.n+1),
          chance D.n (count (member S B) (r.val+1)/(D.cut (i.val+1):ℝ)) c * g i c := by
      have h := probe_mean (fun p : Fin (D.cut (i.val+1)) => p.val < r.val+1 ∧ member S B p.val) D.n (g i)
      rw [fin_count _ (Nat.succ_le_of_lt h1),Fintype.card_fin] at h
      exact h
    rw [if_pos hr]
    set E := ∑ c ∈ range (D.n+1), chance D.n (count (member S B) (r.val+1)/(D.cut (i.val+1):ℝ)) c * g i c
    have h3 (U : Windows (D.block i) D.u) : windowWeight (D.block i) D.u U *
        ∑ f : Fin D.n → Fin (D.cut (i.val+1)), 1/(D.cut (i.val+1):ℝ)^D.n *
          (if r ∈ U.1 then g i (found S B (r.val+1) f) else 0) =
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

/-- Estimate for the name c with the weight g of the number of probes. -/
def touch (g : ℕ → ℝ) (ω : D.Step) (c : Fin m) : ℝ :=
  if B.symm c ∈ ω.2.1.1 then (if c ∈ S then D.lift ω.1 (B.symm c).val *
    g (found S B ((B.symm c).val+1) ω.2.2) else 0) else 0

/-- The rank of c lies in the blocks. -/
def deepRank (c : Fin m) : Prop := D.cut 0 ≤ (B.symm c).val ∧ (B.symm c).val < D.cut D.b

/-- Every mean at a name has the form of a weight times a binomial mean. -/
theorem touch_point (c : Fin m) : ∃ x t : ℝ, 0 < x ∧ x ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    (∀ g, ∑ ω, D.stepW ω * D.touch S B g ω c = t*∑ e ∈ range (D.n+1), chance D.n x e*g e) ∧
    (D.deepRank B c → c ∈ S → ∃ i, B.symm c ∈ D.block i ∧ t = 1/(((B.symm c).val:ℝ)+1) ∧
      x = count (member S B) ((B.symm c).val+1)/(D.cut (i.val+1):ℝ)) ∧
    (¬(D.deepRank B c ∧ c ∈ S) → t = 0) := by
  have key : ¬(D.deepRank B c ∧ c ∈ S) →
      ∀ g, ∑ ω, D.stepW ω * D.touch S B g ω c = 0 := by
    intro h g
    refine sum_eq_zero fun ω _ => ?_
    have h1 : D.touch S B g ω c = 0 := by
      unfold touch
      split
      · rename_i h2
        have h3 := D.mem_block.mp (D.window_block ω h2)
        refine if_neg fun h4 => h ⟨⟨?_,?_⟩,h4⟩
        · exact (D.cut_mono (Nat.zero_le _) ω.1.isLt.le).trans h3.1
        · exact h3.2.trans_le (D.cut_mono (Nat.succ_le_of_lt ω.1.isLt) le_rfl)
      · rfl
    rw [h1,mul_zero]
  by_cases h : D.deepRank B c ∧ c ∈ S
  · obtain ⟨⟨h1,h2⟩,hS⟩ := h
    obtain ⟨i,hi⟩ := D.block_exists h1 h2
    set r := B.symm c with hr
    have hBr : B r = c := by rw [hr]; exact B.apply_symm_apply c
    have hm : member S B r.val := by unfold member; rw [pos_fin,hBr]; exact hS
    have hc0 : (0:ℝ) < D.cut (i.val+1) := Nat.cast_pos.mpr (D.next_pos i)
    have hcnt : count (member S B) (r.val+1) = count (member S B) r.val+1 := by
      rw [count_succ,if_pos hm]
    refine ⟨count (member S B) (r.val+1)/(D.cut (i.val+1):ℝ),1/((r.val:ℝ)+1),?_,?_,by positivity,?_,?_,
      fun _ _ => ⟨i,hi,rfl,rfl⟩,fun h3 => absurd ⟨⟨h1,h2⟩,hS⟩ h3⟩
    · rw [hcnt]; push_cast; positivity
    · rw [div_le_one hc0]
      exact Nat.cast_le.mpr ((count_le _ _).trans (Nat.succ_le_of_lt (D.mem_block.mp hi).2))
    · rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) r.val]
    · intro g
      have h3 := D.step_mean_self S B r fun i e => D.lift i r.val*g e
      unfold touch
      simp only [if_pos hS,← hr]
      refine h3.trans ?_
      rw [D.block_at hi]
      have hb : (0:ℝ) < D.b := Nat.cast_pos.mpr D.some
      have hu : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
      have hs : (0:ℝ) < D.size i := Nat.cast_pos.mpr (D.size_pos i)
      have hr' : (0:ℝ) < (r.val:ℝ)+1 := by positivity
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun e _ => ?_
      unfold lift
      field_simp
  · refine ⟨1,0,one_pos,le_rfl,le_rfl,zero_le_one,fun g => by rw [key h g,zero_mul],
      fun h1 h2 => absurd ⟨h1,h2⟩ h,fun _ => rfl⟩

/-- Share of the probed positions at a name. -/
def point (c : Fin m) : ℝ := (D.touch_point S B c).choose
/-- Weight of a name at the deep ranks. -/
def heft (c : Fin m) : ℝ := (D.touch_point S B c).choose_spec.choose

theorem point_facts (c : Fin m) : 0 < D.point S B c ∧ D.point S B c ≤ 1 ∧ 0 ≤ D.heft S B c ∧
    D.heft S B c ≤ 1 ∧ (∀ g, ∑ ω, D.stepW ω * D.touch S B g ω c =
      D.heft S B c*∑ e ∈ range (D.n+1), chance D.n (D.point S B c) e*g e) ∧
    (D.deepRank B c → c ∈ S → ∃ i, B.symm c ∈ D.block i ∧
      D.heft S B c = 1/(((B.symm c).val:ℝ)+1) ∧
      D.point S B c = count (member S B) ((B.symm c).val+1)/(D.cut (i.val+1):ℝ)) ∧
    (¬(D.deepRank B c ∧ c ∈ S) → D.heft S B c = 0) := (D.touch_point S B c).choose_spec.choose_spec

/-- Sum of the weights divided by the shares. -/
theorem heft_sum {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ∀ i < D.b, (D.cut (i+1):ℝ) ≤ ρ*D.cut i) :
    ∑ c, D.heft S B c/D.point S B c ≤ ρ*H (D.cut D.b) := by
  rw [← Equiv.sum_comp B]
  have h1 (r : Fin m) : D.heft S B (B r)/D.point S B (B r) ≤
      if r.val < D.cut D.b then (if member S B r.val then
        ρ*(1/((count (member S B) r.val:ℝ)+1)) else 0) else 0 := by
    obtain ⟨p1,p2,p3,p4,p5,p6,p7⟩ := D.point_facts S B (B r)
    by_cases h : D.deepRank B (B r) ∧ B r ∈ S
    · obtain ⟨i,hi,e1,e2⟩ := p6 h.1 h.2
      rw [Equiv.symm_apply_apply] at hi e1 e2
      have hm : member S B r.val := by unfold member; rw [pos_fin]; exact h.2
      have h2 := h.1.2
      rw [Equiv.symm_apply_apply] at h2
      rw [if_pos h2,if_pos hm,e1,e2,count_succ,if_pos hm]
      push_cast
      set k := (count (member S B) r.val:ℝ)
      have hk : 0 ≤ k := Nat.cast_nonneg _
      have hc0 : (0:ℝ) < D.cut (i.val+1) := Nat.cast_pos.mpr (D.next_pos i)
      have h3 : (D.cut (i.val+1):ℝ) ≤ ρ*((r.val:ℝ)+1) := by
        refine (hr i i.isLt).trans (mul_le_mul_of_nonneg_left ?_ hρ)
        have : (D.cut i:ℝ) ≤ r.val := Nat.cast_le.mpr (D.mem_block.mp hi).1
        linarith
      have e3 : 1/((r.val:ℝ)+1)/((k+1)/(D.cut (i.val+1):ℝ)) =
          (D.cut (i.val+1):ℝ)/(((r.val:ℝ)+1)*(k+1)) := by field_simp
      rw [e3,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_right h3 (show 0 ≤ k+1 by linarith)
      linarith
    · rw [p7 h,zero_div]
      split
      · split; exacts [by positivity,le_rfl]
      · exact le_rfl
  refine (sum_le_sum fun r _ => h1 r).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < D.cut D.b then
    (if member S B j then ρ*(1/((count (member S B) j:ℝ)+1)) else 0) else 0) m,← sum_filter]
  have h2 : (range m).filter (· < D.cut D.b) = range (D.cut D.b) := by
    ext j; simp only [mem_filter,mem_range]; have := D.last; omega
  rw [h2,count_sum (member S B) (fun c => ρ*(1/((c:ℝ)+1))),← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hρ
  unfold H
  exact sum_le_sum_of_subset_of_nonneg (range_mono (count_le _ _)) fun _ _ _ => by positivity

variable {S B}

theorem touch_abs {g : ℕ → ℝ} {K : ℝ} (hg : ∀ e ≤ D.n, |g e| ≤ K*(1/((e:ℝ)+1))) (ω : D.Step)
    (c : Fin m) : |D.touch S B g ω c| ≤ K*D.touch S B (fun e => 1/((e:ℝ)+1)) ω c := by
  unfold touch
  split
  · rename_i h
    split
    · have h0 := (D.lift_bounds (D.window_block ω h)).1
      rw [abs_mul,abs_of_nonneg h0]
      have := mul_le_mul_of_nonneg_left (hg _ (hits_le (fun p : Fin (D.cut (ω.1.val+1)) =>
        p.val < (B.symm c).val+1 ∧ member S B p.val) ω.2.2)) h0
      exact this.trans_eq (by unfold found; ring)
    · simp
  · simp

theorem touch_size (ω : D.Step) (c : Fin m) : 0 ≤ D.touch S B (fun e => 1/((e:ℝ)+1)) ω c ∧
    D.touch S B (fun e => 1/((e:ℝ)+1)) ω c ≤ if B.symm c ∈ ω.2.1.1 then (D.b:ℝ)/D.u else 0 := by
  have hbu : (0:ℝ) ≤ (D.b:ℝ)/D.u := by positivity
  unfold touch
  split
  · rename_i h
    obtain ⟨h0,_,h1⟩ := D.lift_bounds (D.window_block ω h)
    split
    · refine ⟨mul_nonneg h0 (by positivity),?_⟩
      refine (mul_le_of_le_one_right h0 ?_).trans h1
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α:=ℝ) (found S B ((B.symm c).val+1) ω.2.2)]
    · exact ⟨le_rfl,hbu⟩
  · exact ⟨le_rfl,le_rfl⟩

omit [NeZero m] in
theorem window_count (B : Ballot m) (ω : D.Step) (y : ℝ) :
    ∑ c, (if B.symm c ∈ ω.2.1.1 then y else 0) = D.u*y := by
  rw [Equiv.sum_comp B.symm fun r => if r ∈ ω.2.1.1 then y else 0,sum_ite_mem,univ_inter,sum_const,
    (mem_powersetCard.mp ω.2.1.2).2,nsmul_eq_mul]

theorem touch_total (ω : D.Step) : ∑ c, D.touch S B (fun e => 1/((e:ℝ)+1)) ω c ≤ D.b := by
  have hu : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
  refine (sum_le_sum fun c _ => (D.touch_size (S:=S) (B:=B) ω c).2).trans_eq ?_
  rw [D.window_count]; field_simp

theorem touch_card (ω : D.Step) :
    ((univ.filter fun c => D.touch S B (fun e => 1/((e:ℝ)+1)) ω c ≠ 0).card:ℝ) ≤ D.u := by
  have h1 := D.window_count B ω 1
  rw [mul_one] at h1
  rw [← h1,sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
  refine Nat.cast_le.mpr (card_le_card fun c hc => ?_)
  simp only [mem_filter,mem_univ,true_and] at hc ⊢
  by_contra h
  exact hc (if_neg h)

/-- The estimates use only the positions read. -/
theorem touch_reads {B' : Ballot m} {ω : D.Step} (h : ∀ r ∈ D.asked ω, B r = B' r) (g : ℕ → ℝ) :
    D.touch S B g ω = D.touch S B' g ω := by
  have h2 (r : Fin m) (hr : r ∈ ω.2.1.1) : B r = B' r :=
    h r (mem_union_left _ (mem_union_right _ hr))
  have h3 (s : Fin D.n) : B (pos m (ω.2.2 s).val) = B' (pos m (ω.2.2 s).val) :=
    h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ s)))
  have hf (r : ℕ) : found S B r ω.2.2 = found S B' r ω.2.2 := by
    unfold found hits member; simp only [h3]
  funext c
  have h4 : B.symm c ∈ ω.2.1.1 → B.symm c = B'.symm c := fun h5 => by
    rw [Equiv.eq_symm_apply,← h2 _ h5,Equiv.apply_symm_apply]
  have h5 : B'.symm c ∈ ω.2.1.1 → B.symm c = B'.symm c := fun h5 => by
    rw [Equiv.symm_apply_eq,h2 _ h5,Equiv.apply_symm_apply]
  unfold touch
  by_cases h6 : B.symm c ∈ ω.2.1.1
  · rw [← h4 h6,hf]
  · have h7 : B'.symm c ∉ ω.2.1.1 := fun h7 => h6 (by rw [h5 h7]; exact h7)
    rw [if_neg h6,if_neg h7]

#print axioms JointRanks.Degree.Plan.touch_point
#print axioms JointRanks.Degree.Plan.heft_sum
#print axioms JointRanks.Degree.Plan.touch_reads
end JointRanks.Degree.Plan
