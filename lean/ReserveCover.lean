import DeepField
import PilotCover

/-! The first and the deep ranks are covered by the rule with a reserve and separate payments. -/
noncomputable section
namespace JointRanks.Degree.Plan
open Finset Real JointRanks.Reading
variable {m : ℕ} [NeZero m] {D : Plan m} {N : ℕ} {Z : D.Tune} {S : Finset (Fin m)}

omit [NeZero m] in
/-- Names with a full reserve cover all lower ranks. -/
theorem left_over {B : Ballot m} {x z : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hz : ∀ c, min 1 (x c) ≤ z c) (k : ℕ) [NeZero m] :
    1-collected (ranked B z) k ≤ max (1-collected (ranked B x) k) 0 := by
  have hz0 (c) : 0 ≤ z c := (le_min zero_le_one (hx c)).trans (hz c)
  by_cases h : ∃ j ∈ range k, 1 ≤ ranked B x j
  · obtain ⟨j,hj,h1⟩ := h
    have h2 : 1 ≤ ranked B z j := by
      have := hz (B (pos m j)); unfold ranked at h1 ⊢; rwa [min_eq_left h1] at this
    have h3 := single_le_sum (f:=ranked B z) (fun i _ => hz0 _) hj
    refine le_trans ?_ (le_max_right _ _)
    unfold collected; linarith
  · push Not at h
    refine le_trans ?_ (le_max_left _ _)
    have h1 : collected (ranked B x) k ≤ collected (ranked B z) k := sum_le_sum fun j hj => by
      have := hz (B (pos m j)); have h2 := h j hj
      unfold ranked at h2 ⊢; rwa [min_eq_right h2.le] at this
    linarith

theorem room_ratio {R z k c : ℝ} (_g0 : 0 ≤ R) (g1 : R ≤ 1) (hz : 0 < z) (hc : 0 ≤ c) (hk : 0 ≤ k)
    (h : 1-c ≤ k) : R-z-c ≤ R^2*k/(4*z) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total c 1 with h9 | h9
  · have h10 : 0 ≤ 1-c := by linarith
    have h11 := mul_le_mul_of_nonneg_left h (sq_nonneg R)
    have h12 : 0 ≤ (R*(1-c)-2*z)^2 := sq_nonneg _
    have h13 : R^2*(1-c)^2 ≤ R^2*(1-c) :=
      mul_le_mul_of_nonneg_left (pow_le_of_le_one h10 (by linarith) two_ne_zero) (sq_nonneg R)
    have h14 : R-c ≤ R*(1-c) := by linarith [mul_le_of_le_one_left hc g1]
    have h15 := mul_le_mul_of_nonneg_right h14 (by linarith : 0 ≤ 4*z)
    linarith
  · have h10 : R-z-c ≤ 0 := by linarith
    exact (mul_nonpos_of_nonpos_of_nonneg h10 (by linarith)).trans (mul_nonneg (sq_nonneg _) hk)

/-- Utility at a deep rank that is left by the payments and the pilot names. -/
theorem deep_point {τ : ℝ} (hτ : 0 ≤ τ) (hvτ : ((2*Z.q:ℕ):ℝ)^2 ≤ 3*τ*D.cut 0) {B : Ballot m}
    {u : Fin m → ℝ} (hu : agrees B u) {z : Fin m → ℝ} (hz0 : ∀ c, 0 ≤ z c) {a : Fin m}
    (h1 : D.deepRank B a) (h2 : a ∈ S) : ∃ c k : ℝ, 0 ≤ c ∧ 0 ≤ k ∧ 1-c ≤ k ∧
      Z.hi S B a = k/(((B.symm a).val:ℝ)+1) ∧
      u a ≤ (∑ c, z c*u c)+τ*(∑ c ∈ S, u c)+
        max (1-collected (ranked B z) D.h-z a-c) 0/(((B.symm a).val:ℝ)+1) := by
  have hh0 : D.h ≤ D.cut 0 := D.head
  obtain ⟨p1,p2,p3,p4,_,p6,_⟩ := D.point_facts S B a
  obtain ⟨i,hi,e1,e2⟩ := p6 h1 h2
  have h1 := h1.1
  set r := B.symm a with hr
  have hBr : B r = a := by rw [hr]; exact B.apply_symm_apply a
  have hr1 : (0:ℝ) < (r.val:ℝ)+1 := by positivity
  have ht (i : Fin m) : 0 ≤ (if i ∈ S then τ else 0) := by split; exacts [hτ,le_rfl]
  have h3 := ballot_shortfall hu (y:=fun i => z i+if i ∈ S then τ else 0)
    (fun i => add_nonneg (hz0 i) (ht i)) a
  rw [← hr] at h3
  have e0 : ∑ i, (z i+if i ∈ S then τ else 0)*u i = (∑ c, z c*u c)+τ*∑ c ∈ S, u c := by
    simp only [add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_mem,univ_inter,mul_sum]
  rw [e0] at h3
  set C := count (member S B) (r.val+1) with hC
  have hc0 : (0:ℝ) < D.cut (i.val+1) := Nat.cast_pos.mpr (D.next_pos i)
  have h4 : collected (ranked B z) D.h+z a+τ*C ≤
      collected (ranked B fun i => z i+if i ∈ S then τ else 0) (r.val+1) := by
    have e1 : collected (ranked B fun i => z i+if i ∈ S then τ else 0) (r.val+1) =
        collected (ranked B z) (r.val+1)+∑ j ∈ range (r.val+1), if member S B j then τ else 0 := by
      unfold collected ranked member
      rw [← sum_add_distrib]
      rfl
    have e2 : collected (ranked B z) (r.val+1) = collected (ranked B z) r.val+z a := by
      unfold collected
      rw [sum_range_succ,ranked,pos_fin,hBr]
    have e3 : collected (ranked B z) D.h ≤ collected (ranked B z) r.val :=
      sum_le_sum_of_subset_of_nonneg (range_mono (hh0.trans h1)) fun i _ _ => hz0 _
    have e4 : ∑ j ∈ range (r.val+1), (if member S B j then τ else 0) = τ*C := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]; rfl
    rw [e1,e2,e4]
    linarith
  have hq2 : 0 < 2*Z.q := by have := Z.hq; omega
  obtain ⟨k0,_,_,k3⟩ := kernel_bounds hq2 p1.le p2
  have hC0 : (0:ℝ) ≤ C := Nat.cast_nonneg _
  refine ⟨τ*C,kernel (2*Z.q) (D.point S B a),mul_nonneg hτ hC0,k0,?_,?_,?_⟩
  · refine le_trans ?_ k3
    rw [e2]
    have h6 : (D.cut 0:ℝ) ≤ D.cut (i.val+1) :=
      Nat.cast_le.mpr (D.cut_mono (Nat.zero_le _) (Nat.succ_le_of_lt i.isLt))
    have h7 : (((2*Z.q:ℕ):ℝ)^2-1)*((C:ℝ)/(D.cut (i.val+1):ℝ))/3 ≤ τ*C := by
      rw [mul_div_assoc',div_div,div_le_iff₀ (by positivity)]
      have h8 : ((2*Z.q:ℕ):ℝ)^2-1 ≤ 3*τ*D.cut (i.val+1) := by
        have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 3*τ)
        linarith
      have := mul_le_mul_of_nonneg_right h8 hC0
      linarith
    linarith
  · unfold Tune.hi; rw [e1]; ring
  · have := div_le_div_of_nonneg_right (max_le_max_right 0 (sub_le_sub_left h4 1)) hr1.le
    rw [show 1-collected (ranked B z) D.h-z a-τ*C = 1-(collected (ranked B z) D.h+z a+τ*C) by ring]
    linarith

/-- The three bounds for the target of one ballot. -/
theorem gain_point {τ : ℝ} (hτ : 0 ≤ τ) (hvτ : ((2*Z.q:ℕ):ℝ)^2 ≤ 3*τ*D.cut 0) {B : Ballot m}
    {u : Fin m → ℝ} (hu : agrees B u) {x z : Fin m → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hz : ∀ c, min 1 (x c) ≤ z c) (a : Fin m) :
    D.target S B u a ≤ (∑ c, z c*u c)+τ*(∑ c ∈ S, u c)+sampleCharge D.h B x a+2*Z.lo S B a ∧
    (0 < z a → D.target S B u a ≤ (∑ c, z c*u c)+τ*(∑ c ∈ S, u c)+sampleCharge D.h B x a+
      D.rest B x^2*Z.hi S B a/(4*z a)) ∧
    (1 ≤ z a → D.target S B u a ≤ (∑ c, z c*u c)+τ*(∑ c ∈ S, u c)) := by
  have hz0 (c) : 0 ≤ z c := (le_min zero_le_one (hx c)).trans (hz c)
  have hs0 : 0 ≤ sampleCharge D.h B x a := (rank_bounds (by decide) (fun i => hx _)).1
  obtain ⟨b0,b1,_⟩ := Tune.facts (Z:=Z) (S:=S) B a
  have hl0 := Tune.lo_nonneg (Z:=Z) (S:=S) B a
  have hS0 : 0 ≤ τ*∑ c ∈ S, u c := mul_nonneg hτ (sum_nonneg fun c _ => hu.1 c)
  have hZ0 : 0 ≤ ∑ c, z c*u c := sum_nonneg fun c _ => mul_nonneg (hz0 c) (hu.1 c)
  have hh0 : D.h ≤ D.cut 0 := D.head
  have hR0 (h : 0 < z a) : 0 ≤ D.rest B x^2*Z.hi S B a/(4*z a) :=
    div_nonneg (mul_nonneg (sq_nonneg _) b0) (by linarith)
  have hr1 : (0:ℝ) < ((B.symm a).val:ℝ)+1 := by positivity
  by_cases h1 : (B.symm a).val < D.h
  · have h3 : ¬((D.cut 0 ≤ (B.symm a).val ∧ (B.symm a).val < D.cut D.b) ∧ a ∈ S) := by omega
    have h2 := ballot_shortfall hu hz0 a
    unfold target
    rw [if_pos h1,if_neg h3,add_zero]
    have h4 : max (1-collected (ranked B z) ((B.symm a).val+1)) 0/(((B.symm a).val:ℝ)+1) ≤
        sampleCharge D.h B x a := by
      rw [sample_inside x a h1]
      exact div_le_div_of_nonneg_right (max_le (left_over hx hz _) (le_max_right _ _)) hr1.le
    refine ⟨by linarith,fun h => by have := hR0 h; linarith,fun h => ?_⟩
    have h5 : z a ≤ collected (ranked B z) ((B.symm a).val+1) := by
      unfold collected
      rw [sum_range_succ,ranked,pos_fin,B.apply_symm_apply]
      exact le_add_of_nonneg_left (sum_nonneg fun i _ => hz0 _)
    rw [max_eq_right (by linarith),zero_div] at h2
    linarith
  by_cases h2 : (D.cut 0 ≤ (B.symm a).val ∧ (B.symm a).val < D.cut D.b) ∧ a ∈ S
  · obtain ⟨c,k,c0,k0,ck,ehi,h3⟩ := deep_point (Z:=Z) hτ hvτ hu hz0 h2.1 h2.2
    have h6 := left_over (B:=B) hx hz D.h
    change _ ≤ D.rest B x at h6
    obtain ⟨g0,g1⟩ := D.rest_bounds B hx
    have hza := hz0 a
    unfold target
    rw [if_neg h1,if_pos h2,zero_add]
    have done {Y : ℝ} (hY0 : 0 ≤ Y) (hY : D.rest B x-z a-c ≤ Y) :
        u a ≤ (∑ c, z c*u c)+τ*(∑ c ∈ S, u c)+Y/(((B.symm a).val:ℝ)+1) := by
      have := div_le_div_of_nonneg_right (max_le (le_trans (by linarith :
        1-collected (ranked B z) D.h-z a-c ≤ D.rest B x-z a-c) hY) hY0) hr1.le
      linarith
    refine ⟨?_,fun h => ?_,fun h => ?_⟩
    · have := done k0 (by linarith)
      rw [← ehi] at this
      linarith
    · have := done (div_nonneg (mul_nonneg (sq_nonneg _) k0) (by linarith))
        (room_ratio g0 g1 h c0 k0 ck)
      have e3 : D.rest B x^2*k/(4*z a)/(((B.symm a).val:ℝ)+1) = D.rest B x^2*Z.hi S B a/(4*z a) := by
        rw [ehi]; ring
      rw [e3] at this
      linarith
    · have := done le_rfl (by linarith)
      rwa [zero_div,add_zero] at this
  · unfold target
    rw [if_neg h1,if_neg h2,add_zero]
    exact ⟨by linarith,fun h => by have := hR0 h; linarith,fun _ => by linarith⟩

/-- The same bounds for the mean over the voters. -/
theorem gain_mean {τ : ℝ} (hτ : 0 ≤ τ) (hvτ : ((2*Z.q:ℕ):ℝ)^2 ≤ 3*τ*D.cut 0) (hN : 0 < N)
    {P : Fin N → Ballot m} {u : Fin N → Fin m → ℝ} (hu : ∀ i, agrees (P i) (u i)) (a : Fin m)
    {x : Fin m → ℝ} (hx : (deepField P Z S hN).Good x) {z : Fin m → ℝ}
    (hz : ∀ c, min 1 (x c) ≤ z c) :
    let y := part P u (ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)) a
    let e := τ*(∑ c ∈ S, welfare u c)+if a ∈ S then 0 else D.deepPart P u a
    y ≤ (∑ c, z c*welfare u c)+e+(deepField P Z S hN).a x a+2*(deepField P Z S hN).top a ∧
    (0 < z a → y ≤ (∑ c, z c*welfare u c)+e+(deepField P Z S hN).a x a+
      (deepField P Z S hN).B x a/(4*z a)) ∧
    (1 ≤ z a → y ≤ (∑ c, z c*welfare u c)+e) := by
  intro y e
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have h1 := D.part_target hu S a
  have e1 : ∑ c, z c*welfare u c = (∑ i, ∑ c, z c*u i c)/N := by
    unfold welfare
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun c _ => by rw [← mul_sum]; ring
  have e2 : τ*(∑ c ∈ S, welfare u c) = (∑ i, τ*∑ c ∈ S, u i c)/N := by
    unfold welfare
    rw [← mul_sum,sum_comm,← sum_div]; ring
  have key (f : Fin N → ℝ) (h : ∀ i, D.target S (P i) (u i) a ≤
      (∑ c, z c*u i c)+τ*(∑ c ∈ S, u i c)+f i) : y ≤ (∑ c, z c*welfare u c)+e+(∑ i, f i)/N := by
    have h2 := div_le_div_of_nonneg_right (sum_le_sum fun i (_ : i ∈ univ) => h i) hN'.le
    rw [sum_add_distrib,sum_add_distrib,add_div,add_div,← e1,← e2] at h2
    simp only [y,e]
    linarith
  have g (i) := gain_point (Z:=Z) (S:=S) hτ hvτ (hu i) hx.1 hz a
  refine ⟨?_,fun h => ?_,fun h => ?_⟩
  · refine (key (fun i => sampleCharge D.h (P i) x a+2*Z.lo S (P i) a)
      fun i => by linarith [(g i).1]).trans_eq ?_
    simp only [deepField]
    rw [sum_add_distrib,← mul_sum]; ring
  · refine (key (fun i => sampleCharge D.h (P i) x a+D.rest (P i) x^2*Z.hi S (P i) a/(4*z a))
      fun i => by linarith [(g i).2.1 h]).trans_eq ?_
    simp only [deepField]
    rw [sum_add_distrib,← sum_div]; ring
  · refine (key (fun _ => 0) fun i => by linarith [(g i).2.2 h]).trans_eq ?_
    simp

/-- The charges of one fixed profile. The numbers of the rule do not depend on the profile. -/
abbrev Tune.base (Z : D.Tune) : Field D.Record (Fin m) := deepField (fun _ : Fin 1 => 1) Z ∅ one_pos

/-- The same numbers for another profile. -/
def Tune.rates (Z : D.Tune) (Q : Z.base.Rates) (S : Finset (Fin m)) (P : Fin N → Ballot m) (hN : 0 < N) :
    (deepField P Z S hN).Rates where
  β := Q.β
  κ := Q.κ
  χ := Q.χ
  δ := Q.δ
  ρ := Q.ρ
  h := Q.h
  cap := Q.cap
  t := Q.t
  N := Q.N
  hβ := Q.hβ
  hκ := Q.hκ
  hκ1 := Q.hκ1
  hχ := Q.hχ
  hδ := Q.hδ
  hδ1 := Q.hδ1
  hρ := Q.hρ
  hh := Q.hh
  ht := Q.ht
  hN := Q.hN
  cut := Q.cut
  cut_small := Q.cut_small
  cap_high := Q.cap_high
  cap_charge := Q.cap_charge
  tiny := Q.tiny
  noise₁ := Q.noise₁
  noise₂ := Q.noise₂
  noise₃ := Q.noise₃
  noise₄ := Q.noise₄
  long := Q.long
  loss := Q.loss

def Tune.runs {Q : Z.base.Rates} (R : Q.Runs) (S : Finset (Fin m)) (P : Fin N → Ballot m) (hN : 0 < N) :
    (Z.rates Q S P hN).Runs where
  η := R.η
  ε := R.ε
  N₀ := R.N₀
  hη := R.hη
  hε := R.hε
  hε1 := R.hε1
  hN₀ := R.hN₀
  step := R.step
  slow := R.slow
  run₁ := R.run₁
  run₂ := R.run₂
  total := R.total

/-- The complete lottery: a pilot, the reserve and the payments. -/
def draft {Q : Z.base.Rates} (R : Q.Runs) (l : ℝ) (K : ℕ) (s : ℕ → D.Record) : Fin m → ℝ :=
  (Z.rates Q (D.seen K s) (fun _ : Fin 1 => 1) one_pos).share l
    ((Tune.runs R (D.seen K s) (fun _ : Fin 1 => 1) one_pos).vec fun k => s (K+k)) fun k => s (K+(R.N₀+k))

/-- Two records with the same questions and the same answers. -/
def alike (z z' : D.Record) : Prop := z.2 = z'.2 ∧ ∀ r ∈ D.asked z.2, z.1 r = z'.1 r

section reads
variable {P : Fin N → Ballot m} {hN : 0 < N} {z z' : D.Record}

theorem alike_values (h : alike z z') (x : Fin m → ℝ) :
    (deepField P Z S hN).first x z = (deepField P Z S hN).first x z' ∧
    (deepField P Z S hN).rest x z = (deepField P Z S hN).rest x z' ∧
    (deepField P Z S hN).seen z = (deepField P Z S hN).seen z' ∧
    (deepField P Z S hN).low z = (deepField P Z S hN).low z' ∧
    (deepField P Z S hN).high z = (deepField P Z S hN).high z' := by
  obtain ⟨B,ω⟩ := z
  obtain ⟨B',ω'⟩ := z'
  obtain ⟨e,h⟩ := h
  dsimp only at e h
  subst e
  have h1 (i : Fin m) (hi : i.val < D.h) : B i = B' i :=
    h i (mem_union_left _ (mem_union_left _ (by simp [ranksIn,hi])))
  refine ⟨sample_reads h1 x,?_,D.touch_reads (S:=S) h fun e => 1/((e:ℝ)+1),
    D.touch_reads (S:=S) h fun e => bern D.n Z.q e/2,D.touch_reads (S:=S) h fun e => bern D.n (2*Z.q) e⟩
  change D.rest B x = D.rest B' x
  unfold rest collected
  congr 2
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have him : i < m := hi.trans_le D.head_le
  unfold ranked
  rw [h1 _ (by rw [pos_val him]; exact hi)]

theorem alike_vec {Q : (deepField P Z S hN).Rates} (R : Q.Runs) {s s' : ℕ → D.Record}
    (h : ∀ k < R.N₀, alike (s k) (s' k)) : R.vec s = R.vec s' := by
  funext c
  unfold Field.Rates.Runs.vec Field.reserve
  refine congrArg (· / (R.N₀:ℝ)) ?_
  have key (t : ℕ) (x : Fin m → ℝ) (s s' : ℕ → D.Record) (h : ∀ k < t, alike (s k) (s' k)) :
      tally ((deepField P Z S hN).move Q.δ R.η Q.β) (fun x _ => x c) t x s =
        tally ((deepField P Z S hN).move Q.δ R.η Q.β) (fun x _ => x c) t x s' := by
    induction t generalizing x s s' with
    | zero => rfl
    | succ t ih =>
      rw [tally,tally]
      obtain ⟨h1,h2,_,h4,_⟩ := alike_values (P:=P) (Z:=Z) (S:=S) (hN:=hN) (h 0 (Nat.succ_pos t)) x
      have h5 : (deepField P Z S hN).move Q.δ R.η Q.β x (s 0) =
          (deepField P Z S hN).move Q.δ R.η Q.β x (s' 0) := by
        funext i; unfold Field.move Field.push; rw [h1,h2,h4]
      rw [h5,ih _ _ _ fun k hk => h (k+1) (by omega)]
  exact key R.N₀ _ s s' h

theorem alike_share {Q : (deepField P Z S hN).Rates} {l : ℝ} {x : Fin m → ℝ} {s s' : ℕ → D.Record}
    (h : ∀ k < Q.N+Q.N, alike (s k) (s' k)) : Q.share l x s = Q.share l x s' := by
  have h1 (c : Fin m) : Q.paid x s c = Q.paid x s' c := by
    unfold Field.Rates.paid
    refine Field.Rates.grant_congr (fun i hi => ?_) fun i hi => ?_
    · obtain ⟨_,h2,h3,h4,_⟩ := alike_values (P:=P) (Z:=Z) (S:=S) (hN:=hN) (h i (by omega)) x
      exact ⟨by rw [h3],by unfold Field.gain; rw [h2,h4]⟩
    · obtain ⟨_,h2,_,h4,h5⟩ := alike_values (P:=P) (Z:=Z) (S:=S) (hN:=hN) (h (Q.N+i) (by omega)) x
      unfold Field.skew; rw [h2,h4,h5]
  funext c
  unfold Field.Rates.share Field.Rates.mass
  simp only [h1]
end reads

variable {Q : Z.base.Rates} (R : Q.Runs) {l : ℝ} {K : ℕ}

theorem draft_lottery (hl : 0 < l) (s : ℕ → D.Record) : Reading.lottery (draft R l K s) := by
  have : Nonempty (Fin m) := ⟨0⟩
  exact Field.Rates.share_lottery hl (Field.Rates.vec_good _ _).1 _

theorem seen_reads {s s' : ℕ → D.Record} (h : ∀ k < K, alike (s k) (s' k)) : D.seen K s = D.seen K s' := by
  unfold seen
  refine biUnion_congr rfl fun k hk => ?_
  obtain ⟨e,h2⟩ := h k (mem_range.mp hk)
  rw [← e]
  exact image_congr fun r hr => h2 r (mem_union_left _ (mem_union_right _ hr))

theorem draft_reads {s s' : ℕ → D.Record} (h : ∀ k < K+(R.N₀+(Q.N+Q.N)), alike (s k) (s' k)) :
    draft R l K s = draft R l K s' := by
  unfold draft
  rw [seen_reads fun k hk => h k (by omega)]
  have h1 := alike_vec (Tune.runs R (D.seen K s') (fun _ : Fin 1 => 1) one_pos)
    (s:=fun k => s (K+k)) (s':=fun k => s' (K+k)) fun k hk => h (K+k) (by
      have : k < R.N₀ := hk
      omega)
  rw [h1]
  exact alike_share fun k hk => h (K+(R.N₀+k)) (by
    have : k < Q.N+Q.N := hk
    omega)

/-- The numbers of the rule do not use the profile. -/
theorem draft_profile (P : Fin N → Ballot m) (hN : 0 < N) {s : ℕ → D.Record} {S : Finset (Fin m)}
    (h : D.seen K s = S) : draft R l K s = (Z.rates Q S P hN).share l
      ((Tune.runs R S P hN).vec fun k => s (K+k)) fun k => s (K+(R.N₀+k)) := by
  subst h; rfl

/-- Lottery of the rule earns this from one sequence of voters and questions. -/
def yield (R : Q.Runs) (l : ℝ) (K : ℕ) (P : Fin N → Ballot m) (w : Fin m → ℝ)
    (s : ℕ → Fin N × D.Step) : ℝ := ∑ c, draft R l K (fun k => D.shown P (s k)) c*w c

theorem yield_reads (P : Fin N → Ballot m) (w : Fin m → ℝ) {s s' : ℕ → Fin N × D.Step}
    (h : ∀ k < K+(R.N₀+(Q.N+Q.N)), s k = s' k) : yield R l K P w s = yield R l K P w s' := by
  unfold yield
  rw [draft_reads R (s:=fun k => D.shown P (s k)) (s':=fun k => D.shown P (s' k)) fun k hk => by
    rw [h k hk]; exact ⟨rfl,fun _ _ => rfl⟩]

theorem draft_rule {T : ℕ} {limit : Asked T m → Prop} (hl : 0 < l) (hT : K+(R.N₀+(Q.N+Q.N)) ≤ T)
    (hR : ∀ ξ : Fin T → D.Step, limit fun j => if j.val < K+(R.N₀+(Q.N+Q.N)) then D.asked (ξ j) else ∅) :
    ∃ r : Rule T m limit, r.Early ∧ ∀ (N : ℕ) (_ : 0 < N) [Nonempty (Fin N)] (P : Fin N → Ballot m)
      (u : Fin N → Fin m → ℝ), Reading.earned r P u =
        draws (D.drawW N) (K+(R.N₀+(Q.N+Q.N))) (yield R l K P (welfare u)) := by
  set U := K+(R.N₀+(Q.N+Q.N)) with hU
  obtain ⟨r,he,hr⟩ := seeded_rule (T:=T) (m:=m) (limit:=limit) D.stepW D.stepW_nonneg D.step_total
    (fun j ω => if j.val < U then D.asked ω else ∅) hR
    (fun ξ x => draft R l K (stream (Ω:=D.Record) fun j => (x j,ξ j)))
    (fun ξ x => draft_lottery R hl _)
    (fun ξ x y h => draft_reads R fun k hk => by
      have hkT : k < T := hk.trans_le hT
      simp only [stream,hkT,dif_pos]
      refine ⟨rfl,fun r hr => h ⟨k,hkT⟩ r ?_⟩
      have hk' : k < U := hk
      simpa [hk'] using hr)
  refine ⟨r,he,fun N hN _ P u => ?_⟩
  rw [hr]
  have he := draws_extra (p:=D.drawW N) (D.drawW_total hN) (T-U) U
    (yield R l K P (welfare u)) fun s s' h => yield_reads R P _ h
  rw [Nat.add_sub_of_le hT] at he
  rw [← he,draws_sampled]
  refine congrArg _ (funext fun z => ?_)
  unfold yield
  rw [draft_reads R (s:=fun k => D.shown P (stream z k))
    (s':=stream (Ω:=D.Record) fun j => (P (z j).1,(z j).2)) fun k hk => by
      have hkT : k < T := hk.trans_le hT
      simp only [stream,hkT,dif_pos,shown]
      exact ⟨rfl,fun _ _ => rfl⟩]

/-- Means over the three groups of draws, one after another. -/
theorem yield_mean (hN : 0 < N) [Nonempty (Fin N)] (P : Fin N → Ballot m) (w : Fin m → ℝ) :
    draws (D.drawW N) (K+(R.N₀+(Q.N+Q.N))) (yield R l K P w) = draws (D.drawW N) K fun s =>
      let S := D.seen K fun k => D.shown P (s k)
      draws (deepField P Z S hN).p (Tune.runs R S P hN).N₀ fun s' =>
        draws (deepField P Z S hN).p ((Z.rates Q S P hN).N+(Z.rates Q S P hN).N) fun s'' =>
          ∑ c, (Z.rates Q S P hN).share l ((Tune.runs R S P hN).vec s') s'' c*w c := by
  rw [draws_split]
  refine congrArg _ (funext fun s => ?_)
  rw [draws_split]
  let S := D.seen K fun k => D.shown P (s k)
  change _ = draws (deepField P Z S hN).p R.N₀ fun s' => draws (deepField P Z S hN).p (Q.N+Q.N) fun s'' =>
    ∑ c, (Z.rates Q S P hN).share l ((Tune.runs R S P hN).vec s') s'' c*w c
  let g (s' s'' : ℕ → D.Record) : ℝ :=
    ∑ c, (Z.rates Q S P hN).share l ((Tune.runs R S P hN).vec s') s'' c*w c
  have h1 (s' s'' : ℕ → Fin N × D.Step) : yield R l K P w (joined K s (joined R.N₀ s' s'')) =
      g (fun k => D.shown P (s' k)) (fun k => D.shown P (s'' k)) := by
    have e1 : D.seen K (fun k => D.shown P (joined K s (joined R.N₀ s' s'') k)) = S :=
      seen_reads fun k hk => by
        have e : joined K s (joined R.N₀ s' s'') k = s k := if_pos hk
        rw [e]; exact ⟨rfl,fun _ _ => rfl⟩
    have e2 (k : ℕ) : joined K s (joined R.N₀ s' s'') (K+(R.N₀+k)) = s'' k := by simp [joined]
    have e3 : (Tune.runs R S P hN).vec (fun k => D.shown P (joined K s (joined R.N₀ s' s'') (K+k))) =
        (Tune.runs R S P hN).vec fun k => D.shown P (s' k) :=
      alike_vec _ fun k hk => by
        have hk : k < R.N₀ := hk
        have e : joined K s (joined R.N₀ s' s'') (K+k) = s' k := by simp [joined,hk]
        rw [e]; exact ⟨rfl,fun _ _ => rfl⟩
    unfold yield
    rw [draft_profile R P hN e1]
    simp only [e2,e3]
    rfl
  simp only [h1]
  have h2 (f : (ℕ → D.Record) → ℝ) (t : ℕ) (hf : ∀ s s' : ℕ → D.Record, (∀ k < t, s k = s' k) → f s = f s') :
      draws (D.drawW N) t (fun s => f fun k => D.shown P (s k)) = draws (deepField P Z S hN).p t f :=
    (D.law_draws P t f hf).symm
  have h3 (s' : ℕ → D.Record) : draws (D.drawW N) (Q.N+Q.N) (fun s'' => g s' fun k => D.shown P (s'' k)) =
      draws (deepField P Z S hN).p (Q.N+Q.N) (g s') := h2 (g s') _ fun a b h => by
    simp only [g]
    rw [alike_share (Q:=Z.rates Q S P hN) (s:=a) (s':=b) fun k hk => by
      rw [h k hk]; exact ⟨rfl,fun _ _ => rfl⟩]
  simp only [h3]
  exact h2 (fun s' => draws (deepField P Z S hN).p (Q.N+Q.N) (g s')) _ fun a b h => by
    simp only [g]
    rw [alike_vec (Tune.runs R S P hN) (s:=a) (s':=b) fun k hk => by
      rw [h k hk]; exact ⟨rfl,fun _ _ => rfl⟩]

/-- Conditions on the scale of the lottery. -/
structure Fits {Q : Z.base.Rates} (R : Q.Runs) (l y : ℝ) : Prop where
  hy : 0 < y
  hl0 : 0 < l
  hl : Z.base.V₀/Q.β+Q.waste+y ≤ l
  spill : R.ε*Z.base.V₀/Q.β+4/Q.β*(R.ε*(4*Z.base.L₁*Q.β/Q.h+Z.base.G₁)) ≤ Q.κ*l
  small : R.ε*(1+1/Q.χ) ≤ Q.κ
  tail : Q.most*exp (-(y^2/(8*Q.N*Q.jump^2))) ≤ Q.κ*Q.β
  short : y ≤ 4*Q.N*Q.jump
  cap : Z.base.ς*(1+Q.cap/(4*Q.δ*Q.β)) ≤ Q.κ

variable {R}

/-- One pilot set. -/
theorem pilot_gain {y τ : ℝ} (h : Fits R l y) (hτ : 0 ≤ τ) (hvτ : ((2*Z.q:ℕ):ℝ)^2 ≤ 3*τ*D.cut 0)
    (hN : 0 < N) {P : Fin N → Ballot m} {u : Fin N → Fin m → ℝ} (hu : ∀ i, agrees (P i) (u i))
    (S : Finset (Fin m)) (a : Fin m) :
    part P u (ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)) a*(1-Q.κ) ≤
      l*draws (deepField P Z S hN).p (Tune.runs R S P hN).N₀ (fun s' =>
        draws (deepField P Z S hN).p ((Z.rates Q S P hN).N+(Z.rates Q S P hN).N) fun s'' =>
          ∑ c, (Z.rates Q S P hN).share l ((Tune.runs R S P hN).vec s') s'' c*welfare u c)+
      (τ*(∑ c ∈ S, welfare u c)+if a ∈ S then 0 else D.deepPart P u a)+(1+10*Q.κ)*Q.β := by
  have hu0 : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
  have hp0 (I : Finset (Fin m)) : 0 ≤ part P u I a :=
    div_nonneg (sum_nonneg fun i _ => by split; exacts [(hu i).1 a,le_rfl]) (Nat.cast_nonneg _)
  have hd0 : 0 ≤ D.deepPart P u a :=
    div_nonneg (sum_nonneg fun i _ => by split; exacts [(hu i).1 a,le_rfl]) (Nat.cast_nonneg _)
  have he : 0 ≤ τ*(∑ c ∈ S, welfare u c)+if a ∈ S then 0 else D.deepPart P u a :=
    add_nonneg (mul_nonneg hτ (sum_nonneg fun c _ => welfare_nonneg hu c)) (by split; exacts [le_rfl,hd0])
  exact Field.Rates.field_rule (Tune.runs R S P hN) h.hy h.hl0 h.hl h.spill h.small h.tail h.short h.cap
    hu0 (Nat.cast_nonneg D.b) (welfare_nonneg hu) (welfare_total hN hu).le he (hp0 _)
    fun x hx z hz => gain_mean hτ hvτ hN hu a hx hz

theorem reserve_cover {T : ℕ} {limit : Asked T m → Prop} {y τ : ℝ} (h : Fits R l y) (hK : 0 < K)
    (hT : K+(R.N₀+(Q.N+Q.N)) ≤ T) (hτ : 0 ≤ τ) (hvτ : ((2*Z.q:ℕ):ℝ)^2 ≤ 3*τ*D.cut 0)
    (h00 : limit fun _ => ∅) (j₀ : Fin T) (h1 : ∀ r : Fin m, limit fun i => if i = j₀ then {r} else ∅)
    (hR : ∀ ξ : Fin T → D.Step, limit fun j => if j.val < K+(R.N₀+(Q.N+Q.N)) then D.asked (ξ j) else ∅) :
    Covered T m limit ((l+τ*K*D.u+m*((1+10*Q.κ)*Q.β+D.b/(D.u*K)))/(1-Q.κ))
      (ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)) := by
  have hm : 0 < m := NeZero.pos m
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hu0 : (0:ℝ) < D.u := Nat.cast_pos.mpr D.draw
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hκ0 := Q.hκ
  have hκ : 0 < 1-Q.κ := by linarith [Q.hκ1]
  have hβ := Q.hβ
  have hl0 := h.hl0
  obtain ⟨r1,he1,hr1⟩ := draft_rule (limit:=limit) R hl0 hT hR
  obtain ⟨r2,he2,hr2⟩ := single_rule j₀ h1 _ D.visit_lottery
  obtain ⟨r3,he3,hr3⟩ := uniform_rule (T:=T) (limit:=limit) hm h00
  set pad := (1+10*Q.κ)*Q.β with hpad
  have hpad0 : 0 ≤ pad := by positivity
  refine ⟨Fin 3,inferInstance,![l/(1-Q.κ),τ*K*D.u/(1-Q.κ),m*(pad+D.b/(D.u*K))/(1-Q.κ)],![r1,r2,r3],
    fun z => by fin_cases z; exacts [he1,he2,he3],?_,?_,?_⟩
  · intro z; fin_cases z
    · change 0 ≤ l/(1-Q.κ); positivity
    · change 0 ≤ τ*K*D.u/(1-Q.κ); positivity
    · change 0 ≤ (m:ℝ)*(pad+D.b/(D.u*K))/(1-Q.κ); positivity
  · simp only [Fin.sum_univ_three]
    change l/(1-Q.κ)+τ*K*D.u/(1-Q.κ)+m*(pad+D.b/(D.u*K))/(1-Q.κ) ≤ _
    rw [add_div,add_div]
  intro N hN P u hu a
  have : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have hp := D.drawW_nonneg (N:=N)
  have ht := D.drawW_total hN
  simp only [Fin.sum_univ_three]
  change _ ≤ l/(1-Q.κ)*Reading.earned r1 P u+τ*K*D.u/(1-Q.κ)*Reading.earned r2 P u+
    m*(pad+D.b/(D.u*K))/(1-Q.κ)*Reading.earned r3 P u
  rw [hr3 N hN P u hu]
  let S (s : ℕ → Fin N × D.Step) := D.seen K fun k => D.shown P (s k)
  let E (s : ℕ → Fin N × D.Step) := draws (deepField P Z (S s) hN).p (Tune.runs R (S s) P hN).N₀ fun s' =>
    draws (deepField P Z (S s) hN).p ((Z.rates Q (S s) P hN).N+(Z.rates Q (S s) P hN).N) fun s'' =>
      ∑ c, (Z.rates Q (S s) P hN).share l ((Tune.runs R (S s) P hN).vec s') s'' c*welfare u c
  have h2 (s : ℕ → Fin N × D.Step) :
      part P u (ranksIn m 0 D.h ∪ ranksIn m (D.cut 0) (D.cut D.b)) a*(1-Q.κ) ≤
        (l*E s+pad)+(τ*(∑ c ∈ S s, welfare u c)+if a ∈ S s then 0 else D.deepPart P u a) := by
    have h3 := pilot_gain h hτ hvτ hN hu (S s) a
    simp only [E]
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
  have h8 : m*(pad+D.b/(D.u*K))/(1-Q.κ)*(1/(m:ℝ)) = (pad+D.b/(D.u*K))/(1-Q.κ) := by field_simp
  have h9 : draws (D.drawW N) K E = Reading.earned r1 P u := by
    rw [hr1 N hN P u,yield_mean R hN P (welfare u)]
  rw [h9] at h3
  rw [h8]
  have e : l/(1-Q.κ)*Reading.earned r1 P u+τ*K*D.u/(1-Q.κ)*Reading.earned r2 P u+
      (pad+D.b/(D.u*K))/(1-Q.κ) = (l*Reading.earned r1 P u+τ*(K*(D.u*Reading.earned r2 P u))+
        (pad+D.b/(D.u*K)))/(1-Q.κ) := by ring
  rw [e,le_div_iff₀ hκ]
  change _ ≤ l*Reading.earned r1 P u+pad+(τ*draws (D.drawW N) K (fun s => ∑ c ∈ S s, welfare u c)+
    draws (D.drawW N) K fun s => if a ∈ S s then 0 else D.deepPart P u a) at h3
  linarith

#print axioms JointRanks.Degree.Plan.gain_mean
#print axioms JointRanks.Degree.Plan.yield_mean
#print axioms JointRanks.Degree.Plan.reserve_cover
end JointRanks.Degree.Plan
