import Pilot

/-! The first ranks and the deep ranks are covered by the rule with a pilot, at
an explicit total mass. -/
noncomputable section
namespace JointRanks.Degree.Plan
open Finset Real JointRanks.Reading
variable {m : ℕ} [NeZero m] (D : Plan m) {v N : ℕ}

/-- What the played lottery earns in total. -/
def profit (v K U : ℕ) (η l : ℝ) (P : Fin N → Ballot m) (w : Fin m → ℝ) (s : ℕ → Fin N × D.Step) : ℝ :=
  ∑ c, D.play v K U η l (fun k => D.shown P (s k)) c * w c

theorem profit_reads {K U : ℕ} {η l : ℝ} (P : Fin N → Ballot m) (w : Fin m → ℝ)
    {s s' : ℕ → Fin N × D.Step} (h : ∀ k < K+U, s k = s' k) :
    D.profit v K U η l P w s = D.profit v K U η l P w s' := by
  unfold profit
  rw [D.play_reads (s:=fun k => D.shown P (s k)) (s':=fun k => D.shown P (s' k)) fun k hk => by
    rw [h k hk]; exact ⟨rfl,fun _ _ => rfl⟩]

theorem profit_split {K U : ℕ} {η l : ℝ} (P : Fin N → Ballot m) (w : Fin m → ℝ)
    (s s' : ℕ → Fin N × D.Step) [Nonempty (Fin m)] :
    D.profit v K U η l P w (joined K s s') =
      1/(U*l) * ∑ c, climb (fun y z => D.estimate v (D.seen K fun k => D.shown P (s k)) y (P z.1) z.2)
        η l U (fun _ => 0) s' c * w c := by
  have h1 : D.seen K (fun k => D.shown P (joined K s s' k)) = D.seen K fun k => D.shown P (s k) := by
    unfold seen
    refine biUnion_congr rfl fun k hk => ?_
    have e : joined K s s' k = s k := if_pos (mem_range.mp hk)
    exact congrArg (fun z => (D.shown P z).2.2.1.1.image (D.shown P z).1) e
  have h2 (k : ℕ) : joined K s s' (K+k) = s' k := by simp [joined]
  unfold profit play
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [h1]
  simp only [h2]
  have h3 : climb (fun y z => D.estimate v (D.seen K fun k => D.shown P (s k)) y (P z.1) z.2)
      η l U (fun _ => 0) s' = climb (fun y (ω : D.Record) => D.estimate v
        (D.seen K fun k => D.shown P (s k)) y ω.1 ω.2) η l U (fun _ => 0) fun k => D.shown P (s' k) :=
    climb_map (Z:=fun y (ω : D.Record) => D.estimate v (D.seen K fun k => D.shown P (s k)) y ω.1 ω.2)
      (D.shown P) U (fun _ => 0) s'
  rw [h3]
  ring

/-- The rule plays the recorded vector. -/
theorem play_rule {T : ℕ} {limit : Asked T m → Prop} {K U : ℕ} {η l : ℝ} (hl : 0 < l) (hU : 0 < U)
    (hT : K+U ≤ T)
    (hR : ∀ ξ : Fin T → D.Step, limit fun j => if j.val < K+U then D.asked (ξ j) else ∅) :
    ∃ r : Rule T m limit, r.Early ∧ ∀ (N : ℕ) (_ : 0 < N) [Nonempty (Fin N)] (P : Fin N → Ballot m)
      (u : Fin N → Fin m → ℝ), Reading.earned r P u =
        draws (D.drawW N) K fun s => draws (D.drawW N) U fun s' =>
          D.profit v K U η l P (welfare u) (joined K s s') := by
  obtain ⟨r,he,hr⟩ := seeded_rule (T:=T) (m:=m) (limit:=limit) D.stepW D.stepW_nonneg D.step_total
    (fun j ω => if j.val < K+U then D.asked ω else ∅) hR
    (fun ξ x => D.play v K U η l (stream (Ω:=D.Record) fun j => (x j,ξ j)))
    (fun ξ x => D.play_lottery hl hU _)
    (fun ξ x y h => D.play_reads fun k hk => by
      have hkT : k < T := hk.trans_le hT
      simp only [stream,hkT,dif_pos]
      refine ⟨trivial,fun r hr => h ⟨k,hkT⟩ r ?_⟩
      simpa [hk] using hr)
  refine ⟨r,he,fun N hN _ P u => ?_⟩
  rw [hr,← draws_split (D.drawW N) K U (D.profit v K U η l P (welfare u))]
  have he := draws_extra (p:=D.drawW N) (D.drawW_total hN) (T-(K+U)) (K+U)
    (D.profit v K U η l P (welfare u)) fun s s' h => D.profit_reads P _ h
  rw [Nat.add_sub_of_le hT] at he
  rw [← he,draws_sampled]
  refine congrArg _ (funext fun z => ?_)
  unfold profit
  rw [D.play_reads (s:=fun k => D.shown P (stream z k))
    (s':=stream (Ω:=D.Record) fun j => (P (z j).1,(z j).2)) fun k hk => by
      have hkT : k < T := hk.trans_le hT
      simp only [stream,hkT,dif_pos,shown]
      exact ⟨trivial,fun _ _ => trivial⟩]

omit [NeZero m] in
theorem part_target {P : Fin N → Ballot m} {u : Fin N → Fin m → ℝ} (hu : ∀ i, agrees (P i) (u i))
    (S : Finset (Fin m)) (a : Fin m) :
    part P u (ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)) a ≤
      (∑ i, D.target S (P i) (u i) a)/N + if a ∈ S then 0 else D.deepPart P u a := by
  have hN' : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h1 (i : Fin N) : (if (P i).symm a ∈ ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)
      then u i a else 0) ≤ D.target S (P i) (u i) a + if a ∈ S then 0 else
        if D.cut 0 ≤ ((P i).symm a).val ∧ ((P i).symm a).val < D.cut D.b then u i a else 0 := by
    have h0 := (hu i).1 a
    have hh := D.head
    unfold target
    simp only [mem_union,ranksIn,mem_filter,mem_univ,true_and,Nat.zero_le]
    by_cases h1 : ((P i).symm a).val < D.h
    · have h2 : ¬(D.cut 0 ≤ ((P i).symm a).val ∧ ((P i).symm a).val < D.cut D.b) := by omega
      simp [h1,h2]
    · by_cases h2 : D.cut 0 ≤ ((P i).symm a).val ∧ ((P i).symm a).val < D.cut D.b
      · by_cases h3 : a ∈ S <;> simp [h1,h2,h3]
      · simp [h1,h2]
  unfold part
  refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => h1 i) hN').trans_eq ?_
  rw [sum_add_distrib,add_div]
  congr 1
  split
  · simp
  · rfl

omit [NeZero m] in
theorem visit_lottery : Reading.lottery fun r => D.visit r/D.u := by
  have hu : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
  refine ⟨fun r => div_nonneg (D.visit_nonneg r) hu.le,?_⟩
  rw [← sum_div,D.visit_total,div_self hu.ne']

theorem probe_cover {T : ℕ} {limit : Asked T m → Prop} {K U : ℕ} {η l τ ρ C : ℝ}
    (hl : 0 < l) (hη : 0 < η) (hK : 0 < K) (hU : 0 < U) (hT : K+U ≤ T) (hC : 0 ≤ C) (hτ : 0 ≤ τ)
    (hρ : 0 ≤ ρ) (hv0 : 0 < v) (hv : v ≤ D.n+1) (hb : ∀ i ≤ D.n, |bern D.n v i| ≤ C/((i:ℝ)+1))
    (hvτ : (v:ℝ)^2 ≤ 3*τ*D.cut 0) (hr : ∀ i < D.b, (D.cut (i+1):ℝ) ≤ ρ*D.cut i)
    (hs : η*(1+D.b*C/D.u) ≤ 1) (h00 : limit fun _ => ∅) (j₀ : Fin T)
    (h1 : ∀ r : Fin m, limit fun i => if i = j₀ then {r} else ∅)
    (hR : ∀ ξ : Fin T → D.Step, limit fun j => if j.val < K+U then D.asked (ξ j) else ∅) :
    Covered T m limit (l + τ*K*D.u + m*((V (D.deepL ρ v) +
        η/2*(4+34*(D.b*C)^2/(D.u*(D.n+1))))/l + 2/(U*η) + D.b/(D.u*K)))
      (ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)) := by
  have hm : 0 < m := NeZero.pos m
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have : Nonempty (Fin m) := ⟨0⟩
  have hU' : (0:ℝ) < U := Nat.cast_pos.mpr hU
  have hu0 : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
  have hV : 0 ≤ V (D.deepL ρ v) := by
    refine le_trans ?_ (price_bound (L:=D.deepL ρ v) (xs:=[]) (by simp))
    simpa [prefixCost] using D.deepL_nonneg (v:=v) hρ
  obtain ⟨r1,he1,hr1⟩ := D.play_rule (v:=v) (η:=η) (limit:=limit) hl hU hT hR
  obtain ⟨r2,he2,hr2⟩ := single_rule j₀ h1 _ D.visit_lottery
  obtain ⟨r3,he3,hr3⟩ := uniform_rule (T:=T) (limit:=limit) hm h00
  set pad := (V (D.deepL ρ v) + η/2*(4+34*(D.b*C)^2/(D.u*(D.n+1))))/l + 2/(U*η) with hpad
  have hpad0 : 0 ≤ pad := by positivity
  refine ⟨Fin 3,inferInstance,![l,τ*K*D.u,m*(pad+D.b/(D.u*K))],![r1,r2,r3],
    fun z => by fin_cases z; exacts [he1,he2,he3],?_,?_,?_⟩
  · intro z; fin_cases z
    · exact hl.le
    · change 0 ≤ τ*K*D.u; positivity
    · change 0 ≤ (m:ℝ)*(pad+D.b/(D.u*K)); positivity
  · simp only [Fin.sum_univ_three]
    exact le_rfl
  intro N hN P u hu a
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hp := D.drawW_nonneg (N:=N)
  have ht := D.drawW_total hN
  simp only [Fin.sum_univ_three]
  change _ ≤ l*Reading.earned r1 P u + τ*K*D.u*Reading.earned r2 P u + m*(pad+D.b/(D.u*K))*Reading.earned r3 P u
  rw [hr3 N hN P u hu]
  let S (s : ℕ → Fin N × D.Step) := D.seen K fun k => D.shown P (s k)
  let E (s : ℕ → Fin N × D.Step) := draws (D.drawW N) U fun s' =>
    D.profit v K U η l P (welfare u) (joined K s s')
  have h2 (s : ℕ → Fin N × D.Step) : part P u (ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)) a ≤
      (l*E s + pad) + (τ*(∑ c ∈ S s, welfare u c) + if a ∈ S s then 0 else D.deepPart P u a) := by
    have h3 := D.fair (S:=S s) hN hη.le hC hτ hρ hv0 hv hb hvτ hr hs hu a (l:=l)
    have h4 := climb_bound hl hη hp ht h3 hU
    have h5 : E s = 1/(U*l) * draws (D.drawW N) U (fun s' => ∑ c, climb (fun y z =>
        D.estimate v (S s) y (P z.1) z.2) η l U (fun _ => 0) s' c * welfare u c) := by
      rw [← draws_scale]
      exact congrArg _ (funext fun s' => D.profit_split P (welfare u) s s')
    have h6 : l*E s = draws (D.drawW N) U (fun s' => ∑ c, climb (fun y z =>
        D.estimate v (S s) y (P z.1) z.2) η l U (fun _ => 0) s' c * welfare u c)/U := by
      rw [h5]; field_simp
    rw [← h6] at h4
    have h7 := D.part_target hu (S s) a
    linarith
  clear_value pad
  have h3 := draws_mono hp K h2
  rw [draws_const ht,draws_plus,draws_plus,draws_plus,draws_scale,draws_scale,draws_const ht] at h3
  have h4 := D.missed_deep hN hu hK a
  have h5 := D.seen_welfare hN hu K
  have h6 : ∑ c, (∑ i, D.visit ((P i).symm c))/N*welfare u c = D.u*Reading.earned r2 P u := by
    rw [hr2 N hN P u,mul_sum]
    refine sum_congr rfl fun c _ => ?_
    unfold load
    rw [← sum_div]
    field_simp
  rw [h6] at h5
  have h7 := mul_le_mul_of_nonneg_left h5 hτ
  have h8 : m*(pad+D.b/(D.u*K))*(1/(m:ℝ)) = pad+D.b/(D.u*K) := by field_simp
  rw [h8,hr1 N hN P u]
  refine h3.trans ?_
  have h9 : τ*(K*(D.u*Reading.earned r2 P u)) = τ*K*D.u*Reading.earned r2 P u := by ring
  rw [h9] at h7
  change l*draws (D.drawW N) K E + pad + _ ≤ l*draws (D.drawW N) K E + _ + _
  linarith

#print axioms JointRanks.Degree.Plan.probe_cover
end JointRanks.Degree.Plan
