import ProbePlan

/-! The charge estimated by one update, its mean and its size. -/
noncomputable section
namespace JointRanks.Degree.Plan
open Finset Real JointRanks.Reading
variable {m : ℕ} [NeZero m] (D : Plan m) (v : ℕ) (S : Finset (Fin m))

/-- Weight still missing after the first h ranks. -/
def rest (B : Ballot m) (y : Fin m → ℝ) : ℝ := max (1 - collected (ranked B y) D.h) 0

theorem rest_bounds (B : Ballot m) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    0 ≤ D.rest B y ∧ D.rest B y ≤ 1 :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (collected_nonneg (fun _ => hy _) _)) zero_le_one⟩

def gap (B : Ballot m) (y : Fin m → ℝ) (r : Fin m) : ℝ := max (D.rest B y - y (B r)) 0

theorem gap_bounds (B : Ballot m) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) (r : Fin m) :
    0 ≤ D.gap B y r ∧ D.gap B y r ≤ 1 :=
  ⟨le_max_right _ _,max_le ((sub_le_self _ (hy _)).trans (D.rest_bounds B hy).2) zero_le_one⟩

/-- Weight of a sampled position. -/
def lift (i : Fin D.b) (r : ℕ) : ℝ := (D.b:ℝ)*D.size i/(D.u*((r:ℝ)+1))

/-- Estimated charge at position r. -/
def guess (B : Ballot m) (y : Fin m → ℝ) (ω : D.Step) (r : Fin m) : ℝ :=
  if r ∈ ω.2.1.1 then (if B r ∈ S then D.lift ω.1 r.val * D.gap B y r *
    bern D.n v (found S B r.val ω.2.2) else 0) else 0

/-- Estimated charge of every name. -/
def estimate (y : Fin m → ℝ) (B : Ballot m) (ω : D.Step) (a : Fin m) : ℝ :=
  sampleCharge D.h B y a + D.guess v S B y ω (B.symm a)

/-- The mean charge at position r. -/
def meanCharge (B : Ballot m) (y : Fin m → ℝ) (r : Fin m) : ℝ :=
  ∑ i, if r ∈ D.block i then (if B r ∈ S then D.gap B y r / ((r.val:ℝ)+1) *
    kernel v (count (member S B) r.val/(D.cut (i.val+1):ℝ)) else 0) else 0

variable {v S}

omit [NeZero m] in
theorem window_block (ω : D.Step) {r : Fin m} (h : r ∈ ω.2.1.1) : r ∈ D.block ω.1 :=
  (mem_powersetCard.mp ω.2.1.2).1 h

theorem share_bounds (B : Ballot m) {i : Fin D.b} {r : Fin m} (h : r ∈ D.block i) :
    0 ≤ (count (member S B) r.val:ℝ)/(D.cut (i.val+1):ℝ) ∧
      (count (member S B) r.val:ℝ)/(D.cut (i.val+1):ℝ) < 1 := by
  refine ⟨by positivity,?_⟩
  rw [div_lt_one (Nat.cast_pos.mpr (D.next_pos i))]
  exact Nat.cast_lt.mpr ((count_le _ _).trans_lt (D.mem_block.mp h).2)

theorem guess_mean (hv0 : 0 < v) (hv : v ≤ D.n+1) (B : Ballot m) (y : Fin m → ℝ) (r : Fin m) :
    ∑ ω, D.stepW ω * D.guess v S B y ω r = D.meanCharge v S B y r := by
  have h := D.step_mean S B r fun i c => if B r ∈ S then D.lift i r.val * D.gap B y r * bern D.n v c else 0
  unfold guess meanCharge
  refine h.trans (sum_congr rfl fun i _ => ?_)
  by_cases hr : r ∈ D.block i
  · rw [if_pos hr,if_pos hr]
    by_cases hS : B r ∈ S
    · simp only [if_pos hS]
      obtain ⟨h0,h1⟩ := D.share_bounds (S:=S) B hr
      rw [← bern_sum hv0 hv h0 h1]
      have hb : (0:ℝ) < D.b := Nat.cast_pos.mpr D.some
      have hu : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
      have hs : (0:ℝ) < D.size i := Nat.cast_pos.mpr (D.size_pos i)
      have hr' : (0:ℝ) < (r.val:ℝ)+1 := by positivity
      rw [mul_sum,mul_sum]
      refine sum_congr rfl fun c _ => ?_
      unfold chance lift
      field_simp
    · simp [hS]
  · rw [if_neg hr,if_neg hr]

variable {K : ℝ}

omit [NeZero m] in
theorem bern_flat (hK : 0 ≤ K) (h : ∀ i ≤ D.n, |bern D.n v i| ≤ K/((i:ℝ)+1)) {i : ℕ} (hi : i ≤ D.n) :
    |bern D.n v i| ≤ K :=
  (h i hi).trans (div_le_self hK (by linarith [Nat.cast_nonneg (α:=ℝ) i]))

omit [NeZero m] in
theorem lift_bounds {i : Fin D.b} {r : Fin m} (h : r ∈ D.block i) :
    0 ≤ D.lift i r.val ∧ D.lift i r.val ≤ D.b*D.size i/(D.u*D.cut i) ∧ D.lift i r.val ≤ D.b/D.u := by
  have hu : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
  have hc : (0:ℝ) < D.cut i := Nat.cast_pos.mpr (D.cut_pos i)
  have h1 : (D.cut i:ℝ) ≤ r.val := Nat.cast_le.mpr (D.mem_block.mp h).1
  have h2 : (D.size i:ℝ) ≤ D.cut i := Nat.cast_le.mpr (D.size_le i)
  have h3 : D.lift i r.val ≤ D.b*D.size i/(D.u*D.cut i) := by
    unfold lift
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hu.le
  refine ⟨by unfold lift; positivity,h3,h3.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) hu]
  have := mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ D.b*D.u)
  linarith

theorem guess_size (hK : 0 ≤ K) (h : ∀ i ≤ D.n, |bern D.n v i| ≤ K/((i:ℝ)+1)) (B : Ballot m)
    {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) (ω : D.Step) (r : Fin m) :
    |D.guess v S B y ω r| ≤ D.b*K/D.u := by
  have hr0 : (0:ℝ) ≤ D.b*K/D.u := by positivity
  unfold guess
  split
  · rename_i hr
    split
    · obtain ⟨h0,_,h1⟩ := D.lift_bounds (D.window_block ω hr)
      obtain ⟨g0,g1⟩ := D.gap_bounds B hy r
      rw [abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg g0]
      have h2 := D.bern_flat hK h (hits_le (fun p : Fin (D.cut (ω.1.val+1)) => p.val < r.val ∧
        member S B p.val) ω.2.2)
      calc _ ≤ D.b/D.u*1*K := mul_le_mul (mul_le_mul h1 g1 g0 (by positivity)) h2 (abs_nonneg _)
            (by positivity)
        _ = _ := by ring
    · simpa using hr0
  · simpa using hr0

/-- Mean squared size of the estimates on one ballot. -/
theorem guess_square (_hK : 0 ≤ K) (h : ∀ i ≤ D.n, |bern D.n v i| ≤ K/((i:ℝ)+1)) (B : Ballot m)
    {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∑ ω, D.stepW ω * ∑ r, (D.guess v S B y ω r)^2 ≤ 17*(D.b*K)^2/(D.u*(D.n+1)) := by
  have hb : (0:ℝ) < D.b := Nat.cast_pos.mpr D.some
  have hu : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
  have hn : (0:ℝ) < (D.n:ℝ)+1 := by positivity
  let q (i : Fin D.b) (c : ℕ) : ℝ := (D.b*D.size i/(D.u*D.cut i)*K)^2*(1/((c:ℝ)+1)^2)
  have h1 (ω : D.Step) (r : Fin m) : (D.guess v S B y ω r)^2 ≤
      if r ∈ ω.2.1.1 then (if B r ∈ S then q ω.1 (found S B r.val ω.2.2) else 0) else 0 := by
    unfold guess
    split
    · rename_i hr
      split
      · obtain ⟨h0,h1,_⟩ := D.lift_bounds (D.window_block ω hr)
        obtain ⟨g0,g1⟩ := D.gap_bounds B hy r
        have h2 := h _ (hits_le (fun p : Fin (D.cut (ω.1.val+1)) => p.val < r.val ∧
          member S B p.val) ω.2.2)
        have h3 : |D.lift ω.1 r.val * D.gap B y r * bern D.n v (found S B r.val ω.2.2)| ≤
            D.b*D.size ω.1/(D.u*D.cut ω.1)*K*(1/((found S B r.val ω.2.2:ℝ)+1)) := by
          rw [abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg g0]
          calc _ ≤ D.b*D.size ω.1/(D.u*D.cut ω.1)*1*(K/((found S B r.val ω.2.2:ℝ)+1)) :=
                mul_le_mul (mul_le_mul h1 g1 g0 (by positivity)) h2 (abs_nonneg _) (by positivity)
            _ = _ := by ring
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans_eq ?_
        rw [mul_pow,div_pow _ ((found S B r.val ω.2.2:ℝ)+1),one_pow]
      · simp
    · simp
  have h2 : ∑ ω, D.stepW ω * ∑ r, (D.guess v S B y ω r)^2 ≤ ∑ r, ∑ i, if r ∈ D.block i then
      D.u/((D.b:ℝ)*D.size i) * ∑ c ∈ range (D.n+1),
        chance D.n (count (member S B) r.val/(D.cut (i.val+1):ℝ)) c * (if B r ∈ S then q i c else 0)
      else 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun r _ => ?_
    simp only [← mul_sum]
    rw [← D.step_mean S B r fun i c => if B r ∈ S then q i c else 0]
    exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h1 ω r) (D.stepW_nonneg ω)
  refine h2.trans ?_
  rw [sum_comm]
  have h3 (i : Fin D.b) : ∑ r, (if r ∈ D.block i then D.u/((D.b:ℝ)*D.size i) *
      ∑ c ∈ range (D.n+1), chance D.n (count (member S B) r.val/(D.cut (i.val+1):ℝ)) c *
        (if B r ∈ S then q i c else 0) else 0) ≤ 1/(D.b:ℝ)*(17*(D.b*K)^2/(D.u*(D.n+1))) := by
    have hc : (0:ℝ) < D.cut i := Nat.cast_pos.mpr (D.cut_pos i)
    have hc' : (0:ℝ) < D.cut (i.val+1) := Nat.cast_pos.mpr (D.next_pos i)
    have hs : (0:ℝ) < D.size i := Nat.cast_pos.mpr (D.size_pos i)
    have hs1 : (D.size i:ℝ) ≤ D.cut i := Nat.cast_le.mpr (D.size_le i)
    have hc2 : (D.cut (i.val+1):ℝ) ≤ 2*D.cut i := by exact_mod_cast D.twice i i.isLt
    have hn1 : (D.n:ℝ)+1 ≤ D.cut i := by
      exact_mod_cast D.deep.trans (D.cut_mono (Nat.zero_le _) i.isLt.le)
    set β := (D.cut (i.val+1):ℝ)/((D.n:ℝ)+1) with hβ
    have hβ0 : 0 < β := by positivity
    let g (c : ℕ) : ℝ := if c < D.cut (i.val+1) then
      ∑ e ∈ range (D.n+1), chance D.n ((c:ℝ)/(D.cut (i.val+1):ℝ)) e*(1/((e:ℝ)+1)^2) else 0
    have share {c : ℕ} (h : c < D.cut (i.val+1)) : 0 ≤ (c:ℝ)/(D.cut (i.val+1):ℝ) ∧
        (c:ℝ)/(D.cut (i.val+1):ℝ) ≤ 1 :=
      ⟨by positivity,(div_le_one hc').mpr (Nat.cast_le.mpr h.le)⟩
    have g0 (c : ℕ) : 0 ≤ g c := by
      unfold g; split
      · rename_i h
        exact sum_nonneg fun e _ => mul_nonneg (chance_nonneg (share h).1 (share h).2 e) (by positivity)
      · exact le_rfl
    have g1 (c : ℕ) : g c ≤ 1 := by
      unfold g; split
      · rename_i h; exact reciprocal_one D.n (share h).1 (share h).2
      · exact zero_le_one
    have g2 (c : ℕ) : g c * (c:ℝ)^2 ≤ 2*β^2 := by
      by_cases h : c < D.cut (i.val+1)
      · have h4 := reciprocal_square D.n (share h).1 (share h).2
        have e : g c = ∑ e ∈ range (D.n+1), chance D.n ((c:ℝ)/(D.cut (i.val+1):ℝ)) e*(1/((e:ℝ)+1)^2) :=
          if_pos h
        rw [← e] at h4
        have h5 : g c*(((D.n:ℝ)+1)*(D.n+1)*((c:ℝ)/(D.cut (i.val+1):ℝ))^2) ≤ 2 :=
          le_trans (mul_le_mul_of_nonneg_left (by gcongr; linarith) (g0 c)) h4
        have e2 : g c*(c:ℝ)^2 = g c*(((D.n:ℝ)+1)*(D.n+1)*((c:ℝ)/(D.cut (i.val+1):ℝ))^2)*β^2 := by
          rw [hβ]; field_simp
        rw [e2]
        exact mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      · have : g c = 0 := if_neg h
        rw [this,zero_mul]; positivity
    set M := (D.b*D.size i/(D.u*D.cut i)*K)^2 with hM
    have hM0 : 0 ≤ M := sq_nonneg _
    have h4 (r : Fin m) : (if r ∈ D.block i then D.u/((D.b:ℝ)*D.size i) *
        ∑ c ∈ range (D.n+1), chance D.n (count (member S B) r.val/(D.cut (i.val+1):ℝ)) c *
          (if B r ∈ S then q i c else 0) else 0) ≤
        D.u/((D.b:ℝ)*D.size i)*M*(if member S B r.val then g (count (member S B) r.val) else 0) := by
      have em : member S B r.val ↔ B r ∈ S := by simp [member]
      have hp : 0 ≤ D.u/((D.b:ℝ)*D.size i)*M := by positivity
      split
      · rename_i hr
        by_cases hS : B r ∈ S
        · simp only [if_pos hS,if_pos (em.mpr hS)]
          have h5 : count (member S B) r.val < D.cut (i.val+1) :=
            (count_le _ _).trans_lt (D.mem_block.mp hr).2
          have e : g (count (member S B) r.val) = ∑ e ∈ range (D.n+1), chance D.n
            ((count (member S B) r.val:ℝ)/(D.cut (i.val+1):ℝ)) e*(1/((e:ℝ)+1)^2) := if_pos h5
          rw [e,mul_assoc]
          refine le_of_eq (congrArg _ ?_)
          rw [mul_sum]
          refine sum_congr rfl fun c _ => ?_
          change _*(M*_) = _
          ring
        · simp [hS,em]
      · exact mul_nonneg hp (by split; exacts [g0 _,le_rfl])
    refine (sum_le_sum fun r _ => h4 r).trans ?_
    rw [← mul_sum]
    have h5 := count_sum (member S B) g m
    rw [← Fin.sum_univ_eq_sum_range] at h5
    rw [h5]
    refine (mul_le_mul_of_nonneg_left (square_tail hβ0 g1 g2 _) (by positivity)).trans ?_
    have h6 : 1+8*β ≤ 17*(D.cut i)/((D.n:ℝ)+1) := by
      rw [le_div_iff₀ hn,add_mul,hβ]
      have : 8*((D.cut (i.val+1):ℝ)/((D.n:ℝ)+1))*((D.n:ℝ)+1) = 8*D.cut (i.val+1) := by field_simp
      linarith
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans ?_
    have e : D.u/((D.b:ℝ)*D.size i)*M*(17*(D.cut i)/((D.n:ℝ)+1)) =
        1/(D.b:ℝ)*(17*(D.b*K)^2/(D.u*(D.n+1)))*((D.size i:ℝ)/D.cut i) := by
      rw [hM]; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hc).mpr hs1)
  refine (sum_le_sum fun i _ => h3 i).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

#print axioms JointRanks.Degree.Plan.guess_mean
#print axioms JointRanks.Degree.Plan.guess_size
#print axioms JointRanks.Degree.Plan.guess_square
end JointRanks.Degree.Plan
