import ProbeCost

/-! The estimates meet the conditions of the update rule, and use only the
positions read on a ballot. -/
noncomputable section
namespace JointRanks.Degree.Plan
open Finset Real JointRanks.Reading
variable {m : ℕ} [NeZero m] (D : Plan m) {v : ℕ} {S : Finset (Fin m)} {K : ℝ}

theorem estimate_mean (hv0 : 0 < v) (hv : v ≤ D.n+1) (B : Ballot m) (y : Fin m → ℝ) (a : Fin m) :
    ∑ ω, D.stepW ω * D.estimate v S y B ω a =
      sampleCharge D.h B y a + D.meanCharge v S B y (B.symm a) := by
  unfold estimate
  simp only [mul_add,sum_add_distrib]
  rw [← sum_mul,D.step_total,one_mul,D.guess_mean hv0 hv]

theorem square_sum (n : ℕ) : ∑ i ∈ range n, (1/((i:ℝ)+1))^2 ≤ 2 := by
  have h : ∀ n : ℕ, ∑ i ∈ range (n+1), (1/((i:ℝ)+1))^2 ≤ 2 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : (1/(((n+1:ℕ):ℝ)+1))^2 ≤ 1/((n:ℝ)+1) - 1/(((n+1:ℕ):ℝ)+1) := by
        push_cast
        have p1 : (0:ℝ) < (n:ℝ)+1 := by positivity
        have p2 : (0:ℝ) < (n:ℝ)+1+1 := by positivity
        rw [div_sub_div _ _ p1.ne' p2.ne',div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  cases n with
  | zero => simp
  | succ n => exact (h n).trans (sub_le_self _ (by positivity))

theorem head_square (B : Ballot m) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∑ a, (sampleCharge D.h B y a)^2 ≤ 2 := by
  rw [← Equiv.sum_comp B]
  have h1 (r : Fin m) : (sampleCharge D.h B y (B r))^2 ≤ (1/((r.val:ℝ)+1))^2 := by
    have h0 := (rank_bounds (D:=1) (r:=D.h) (n:=0) (z:=ranked B y) (k:=r.val) (by decide)
      (fun i => hy _)).1
    unfold sampleCharge bill
    rw [Equiv.symm_apply_apply]
    refine pow_le_pow_left₀ h0 ?_ 2
    unfold rankCharge
    split
    · exact div_le_div_of_nonneg_right (max_le (sub_le_self _ (collected_nonneg (fun _ => hy _) _))
        zero_le_one) (by positivity)
    · rw [if_neg (by omega)]; positivity
  refine (sum_le_sum fun r _ => h1 r).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun j => (1/((j:ℝ)+1))^2)]
  exact square_sum m

/-- Law of one draw: a voter and the random questions. -/
def drawW (N : ℕ) (z : Fin N × D.Step) : ℝ := (1:ℝ)/N * D.stepW z.2

omit [NeZero m] in
theorem drawW_nonneg {N : ℕ} (z : Fin N × D.Step) : 0 ≤ D.drawW N z :=
  mul_nonneg (by positivity) (D.stepW_nonneg _)

omit [NeZero m] in
theorem drawW_mean {N : ℕ} (F : Fin N × D.Step → ℝ) :
    ∑ z, D.drawW N z * F z = (∑ i, ∑ ω, D.stepW ω * F (i,ω))/N := by
  rw [Fintype.sum_prod_type,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  exact sum_congr rfl fun ω _ => by unfold drawW; ring

omit [NeZero m] in
theorem drawW_total {N : ℕ} (hN : 0 < N) : ∑ z, D.drawW N z = 1 := by
  have h := D.drawW_mean (N:=N) fun _ => 1
  simp only [mul_one,D.step_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [h]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

/-- The estimates are fair for every set S. -/
theorem fair {N : ℕ} (hN : 0 < N) {η l τ ρ : ℝ} (hη : 0 ≤ η) (hK : 0 ≤ K) (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ)
    (hv0 : 0 < v) (hv : v ≤ D.n+1) (hb : ∀ i ≤ D.n, |bern D.n v i| ≤ K/((i:ℝ)+1))
    (hvτ : (v:ℝ)^2 ≤ 3*τ*D.cut 0) (hr : ∀ i < D.b, (D.cut (i+1):ℝ) ≤ ρ*D.cut i)
    (hs : η*(1+D.b*K/D.u) ≤ 1) {P : Fin N → Ballot m} {u : Fin N → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) (a : Fin m) :
    Fair (D.drawW N) (fun y z => D.estimate v S y (P z.1) z.2) η l (V (D.deepL ρ v))
      (4+34*(D.b*K)^2/(D.u*(D.n+1)))
      ((∑ i, D.target S (P i) (u i) a)/N - τ*∑ c ∈ S, welfare u c) (welfare u) a := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro y hy _ z a h1
    have h2 : sampleCharge D.h (P z.1) y a = 0 := by
      by_cases hi : ((P z.1).symm a).val < D.h
      · rw [sample_inside y a hi]
        have hc : y a ≤ collected (ranked (P z.1) y) (((P z.1).symm a).val+1) := by
          rw [collected,sum_range_succ]
          have hp := collected_nonneg (z:=ranked (P z.1) y) (fun _ => hy _) ((P z.1).symm a).val
          simp only [ranked,pos_fin,Equiv.apply_symm_apply]
          exact le_add_of_nonneg_left hp
        rw [max_eq_right (by linarith),zero_div]
      · exact sample_outside y a hi
    have h3 : D.gap (P z.1) y ((P z.1).symm a) = 0 := by
      unfold gap
      rw [Equiv.apply_symm_apply]
      exact max_eq_right (by linarith [(D.rest_bounds (P z.1) hy).2])
    unfold estimate guess
    rw [h2,h3]
    simp
  · intro y hy _ z a
    have h1 : sampleCharge D.h (P z.1) y a ≤ 1 := (rank_bounds (by decide) (fun i => hy _)).2
    have h2 := (le_abs_self _).trans (D.guess_size (S:=S) hK hb (P z.1) hy z.2 ((P z.1).symm a))
    exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hη).trans hs
  · intro y hy _
    rw [D.drawW_mean fun z => ∑ i, y i * D.estimate v S y (P z.1) z.2 i,div_le_iff₀ hN']
    have h1 (i : Fin N) : ∑ ω, D.stepW ω * ∑ c, y c * D.estimate v S y (P i) ω c ≤
        V (D.deepL ρ v) := by
      refine le_trans (le_of_eq ?_) (D.mean_cost (S:=S) hρ hr hv0 (P i) hy)
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← D.estimate_mean hv0 hv,mul_sum]
      exact sum_congr rfl fun ω _ => by ring
    refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
    simp [mul_comm]
  · intro y hy _
    rw [D.drawW_mean fun z => ∑ i, (D.estimate v S y (P z.1) z.2 i)^2,div_le_iff₀ hN']
    have h1 (i : Fin N) : ∑ ω, D.stepW ω * ∑ c, (D.estimate v S y (P i) ω c)^2 ≤
        4+34*(D.b*K)^2/(D.u*(D.n+1)) := by
      have h2 (ω : D.Step) : ∑ c, (D.estimate v S y (P i) ω c)^2 ≤
          4 + 2*∑ r, (D.guess v S (P i) y ω r)^2 := by
        have e : ∑ r, (D.guess v S (P i) y ω r)^2 =
            ∑ c, (D.guess v S (P i) y ω ((P i).symm c))^2 :=
          (Equiv.sum_comp (P i).symm fun r => (D.guess v S (P i) y ω r)^2).symm
        have h3 := D.head_square (P i) hy
        have h4 : ∑ c, (D.estimate v S y (P i) ω c)^2 ≤ ∑ c, (2*(sampleCharge D.h (P i) y c)^2 +
            2*(D.guess v S (P i) y ω ((P i).symm c))^2) := by
          refine sum_le_sum fun c _ => ?_
          unfold estimate
          nlinarith [sq_nonneg (sampleCharge D.h (P i) y c - D.guess v S (P i) y ω ((P i).symm c))]
        rw [sum_add_distrib,← mul_sum,← mul_sum] at h4
        rw [e]; linarith
      refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h2 ω) (D.stepW_nonneg ω)).trans ?_
      have h5 := D.guess_square (S:=S) hK hb (P i) hy
      have e : ∑ ω, D.stepW ω * (4 + 2*∑ r, (D.guess v S (P i) y ω r)^2) =
          4 + 2*∑ ω, D.stepW ω * ∑ r, (D.guess v S (P i) y ω r)^2 := by
        rw [mul_sum,show (4:ℝ) = ∑ ω, D.stepW ω * 4 by rw [← sum_mul,D.step_total,one_mul],
          ← sum_add_distrib]
        exact sum_congr rfl fun ω _ => by rw [← sum_mul,D.step_total]; ring
      rw [e]
      calc _ ≤ 4+2*(17*(D.b*K)^2/(D.u*(D.n+1))) := by linarith
        _ = _ := by ring
    refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  · intro y hy _
    rw [D.drawW_mean fun z => D.estimate v S y (P z.1) z.2 a]
    have e : (∑ i, D.target S (P i) (u i) a)/N - τ*∑ c ∈ S, welfare u c - ∑ c, y c * welfare u c =
        (∑ i, (D.target S (P i) (u i) a - ∑ c, (y c + if c ∈ S then τ else 0) * u i c))/N := by
      have e1 : τ*∑ c ∈ S, welfare u c + ∑ c, y c * welfare u c =
          (∑ i, ∑ c, (y c + if c ∈ S then τ else 0) * u i c)/N := by
        rw [sum_comm,sum_div]
        have e2 : τ*∑ c ∈ S, welfare u c = ∑ c, (if c ∈ S then τ else 0)*welfare u c := by
          rw [mul_sum]
          simp only [ite_mul,zero_mul,sum_ite_mem,univ_inter]
        rw [e2,← sum_add_distrib]
        refine sum_congr rfl fun c _ => ?_
        unfold welfare
        rw [← mul_sum]; ring
      rw [sum_sub_distrib,sub_div,← e1]; ring
    rw [e]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) hN'.le
    exact (D.mean_gain hv0 hτ hvτ (hu i) hy a).trans_eq (D.estimate_mean hv0 hv (P i) y a).symm

/-- Positions read in one update. -/
def asked (ω : D.Step) : Finset (Fin m) :=
  ranksIn m 0 D.h ∪ ω.2.1.1 ∪ univ.image fun s => pos m (ω.2.2 s).val

omit [NeZero m] in
theorem head_le : D.h ≤ m := D.head.trans ((D.cut_mono (Nat.zero_le _) le_rfl).trans D.last)

theorem asked_card (ω : D.Step) : (D.asked ω).card ≤ D.h + D.u + D.n := by
  unfold asked
  refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans ?_) ?_)
  · rw [ranksIn_card D.head_le,(mem_powersetCard.mp ω.2.1.2).2,Nat.sub_zero]
  · exact card_image_le.trans (by simp)

theorem guess_name (B : Ballot m) (y : Fin m → ℝ) (ω : D.Step) (a : Fin m) :
    D.guess v S B y ω (B.symm a) = ∑ r, if B r = a then D.guess v S B y ω r else 0 := by
  have h (r : Fin m) : (B r = a) ↔ r = B.symm a := by rw [Equiv.eq_symm_apply]
  simp [h]

theorem estimate_reads {B B' : Ballot m} {ω : D.Step} (h : ∀ r ∈ D.asked ω, B r = B' r)
    (y : Fin m → ℝ) : D.estimate v S y B ω = D.estimate v S y B' ω := by
  have h1 (r : Fin m) (hr : r.val < D.h) : B r = B' r :=
    h r (mem_union_left _ (mem_union_left _ (by simp [ranksIn,hr])))
  have h2 (r : Fin m) (hr : r ∈ ω.2.1.1) : B r = B' r :=
    h r (mem_union_left _ (mem_union_right _ hr))
  have h3 (s : Fin D.n) : B (pos m (ω.2.2 s).val) = B' (pos m (ω.2.2 s).val) :=
    h _ (mem_union_right _ (mem_image_of_mem _ (mem_univ s)))
  funext a
  unfold estimate
  rw [sample_reads h1 y,guess_name,guess_name]
  congr 1
  have hc : D.rest B y = D.rest B' y := by
    unfold rest collected
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    unfold ranked
    rw [h1 _ (by rw [pos_val (hi.trans_le D.head_le)]; exact hi)]
  refine sum_congr rfl fun r _ => ?_
  by_cases hr : r ∈ ω.2.1.1
  · have hf : found S B r.val ω.2.2 = found S B' r.val ω.2.2 := by
      unfold found hits member
      simp only [h3]
    unfold guess gap
    rw [hc,hf,h2 r hr]
  · unfold guess
    rw [if_neg hr,if_neg hr,ite_self,ite_self]

#print axioms JointRanks.Degree.Plan.fair
#print axioms JointRanks.Degree.Plan.estimate_reads
end JointRanks.Degree.Plan
