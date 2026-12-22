import SeparatePredict

/-! The threshold for simultaneous separation. Almost largest cost, one lottery that serves all
electorates with the same tables, and names that cannot be predicted are possible together
exactly when b tends to infinity, where b^(d-1) = n/(2√(Cm)). -/
noncomputable section
namespace JointRanks.Predict
open Finset Real Filter Topology JointRanks.Reading JointRanks.Rankings JointRanks.Stationary
open JointRanks.Templates (solo gap_small)
variable {m n d q : ℕ}

/-- A family of electorates with equal tables of order d. Every member has cost at least
(1-δ)2√(Cm) for known ballots. One lottery has distortion at most (1+δ)2√(Cm) on every
electorate with these tables. Every prediction of the set of the first d+1 names has
overlap at most κ with the truth on some member. -/
def Family (δ κ : ℝ) (m n d : ℕ) : Prop := ∃ hk : d+1 ≤ m, ∃ (S : Type) (R : S → Fin n → Ballot m),
  (∀ s s', Agree (tableStats m d) (R s) (R s')) ∧ (∀ s, (1-δ)*(2*√(V 0*m)) ≤ solo (R s)) ∧
  (∃ l : Fin m → ℝ, Reading.lottery l ∧ ∀ s, ∀ Q : Fin n → Ballot m,
    Agree (tableStats m d) (R s) Q → ∀ u : Fin n → Fin m → ℝ, (∀ v, agrees (Q v) (u v)) →
      ∀ a, welfare u a ≤ (1+δ)*(2*√(V 0*m))*∑ c, l c*welfare u c) ∧
  ∀ p : Finset (Fin m) → ℝ, Law p → ∃ s, overlap p (sets hk (R s)) ≤ κ

theorem Family.mono {δ δ' κ κ' : ℝ} (h : Family δ κ m n d) (h1 : δ ≤ δ') (h2 : κ ≤ κ') :
    Family δ' κ' m n d := by
  obtain ⟨hk,S,R,a1,a2,⟨l,hl,a3⟩,a4⟩ := h
  have h0 : 0 ≤ 2*√(V 0*m) := by positivity
  refine ⟨hk,S,R,a1,fun s => (mul_le_mul_of_nonneg_right (by linarith) h0).trans (a2 s),
    ⟨l,hl,fun s Q hQ u hu a => (a3 s Q hQ u hu a).trans ?_⟩,fun p hp => (a4 p hp).imp fun s h =>
      h.trans h2⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h0) ?_
  exact sum_nonneg fun c _ => mul_nonneg (hl.1 c)
    (div_nonneg (sum_nonneg fun v _ => (hu v).1 c) (Nat.cast_nonneg _))

/-- The arithmetic of the conditions on q. Here w is √m, c is √C and P is q^(d-1). -/
theorem large_numbers {c e s ε w q K P N : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (he : 0 < e) (hs1 : 1 ≤ s)
    (hε : 0 < ε) (hε1 : (1+s)*ε ≤ e*c) (hw0 : 0 < w) (hq : 2 ≤ q) (hK : 0 ≤ K) (hP : 1 ≤ P)
    (hN : 0 < N) (b1 : K*q ≤ ε*w^2) (b2 : q^2 ≤ ε*w) (b3 : P*w ≤ ε*N) :
    s+q ≤ e*(c*w) ∧ K*(s+q) ≤ e*w^2 ∧ c*w ≤ e*(c^2*w^2) ∧ (P+1)*w^2 ≤ e*(c*w)*N ∧ c*w ≤ e*w^2 := by
  have hq0 : 0 < q := by linarith
  have hsq : s+q ≤ (1+s)*q := by nlinarith
  have hq2 : q ≤ q^2 := by nlinarith
  have hε4 : (1+s)*ε ≤ e := hε1.trans (mul_le_of_le_one_right he.le hc1)
  have c1 : s+q ≤ e*(c*w) := by
    calc s+q ≤ (1+s)*q^2 := hsq.trans (mul_le_mul_of_nonneg_left hq2 (by positivity))
      _ ≤ (1+s)*(ε*w) := mul_le_mul_of_nonneg_left b2 (by positivity)
      _ = (1+s)*ε*w := by ring
      _ ≤ e*c*w := mul_le_mul_of_nonneg_right hε1 hw0.le
      _ = _ := by ring
  have c2 : 1 ≤ e*(c*w) := by linarith
  refine ⟨c1,?_,?_,?_,?_⟩
  · calc K*(s+q) ≤ K*((1+s)*q) := mul_le_mul_of_nonneg_left hsq hK
      _ = (1+s)*(K*q) := by ring
      _ ≤ (1+s)*(ε*w^2) := mul_le_mul_of_nonneg_left b1 (by positivity)
      _ = (1+s)*ε*w^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hε4 (by positivity)
  · calc c*w = 1*(c*w) := (one_mul _).symm
      _ ≤ e*(c*w)*(c*w) := mul_le_mul_of_nonneg_right c2 (by positivity)
      _ = _ := by ring
  · have h1 : 2*ε ≤ e*c := (mul_le_mul_of_nonneg_right (by linarith) hε.le).trans hε1
    calc (P+1)*w^2 ≤ (2*P)*w^2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2*w*(P*w) := by ring
      _ ≤ 2*w*(ε*N) := mul_le_mul_of_nonneg_left b3 (by positivity)
      _ = 2*ε*(w*N) := by ring
      _ ≤ e*c*(w*N) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  · have h1 : 1 ≤ e*w := c2.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hw0.le hc1) he.le)
    calc c*w ≤ 1*w := mul_le_mul_of_nonneg_right hc1 hw0.le
      _ ≤ e*w*w := mul_le_mul_of_nonneg_right h1 hw0.le
      _ = _ := by ring

/-- The extra voters do not matter. -/
theorem large_extra {ε δ w q P N : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1) (hε3 : ε ≤ δ) (hq0 : 0 < q)
    (hP : 1 ≤ P) (hN : 0 < N) (b2 : q^2 ≤ ε*w) (b3 : P*w ≤ ε*N) :
    1/q+P*q/N ≤ (1+δ)/q := by
  have h5 : P*q*q ≤ δ*N := by
    calc P*q*q = P*q^2 := by ring
      _ ≤ P*(ε*w) := mul_le_mul_of_nonneg_left b2 (by positivity)
      _ = ε*(P*w) := by ring
      _ ≤ ε*(ε*N) := mul_le_mul_of_nonneg_left b3 hε.le
      _ = ε*ε*N := by ring
      _ ≤ δ*N := mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right hε.le hε2).trans hε3) hN.le
  rw [add_div]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ hN hq0]
  exact h5

/-- The constants for a given accuracy. -/
theorem large_constants {δ : ℝ} (hδ : 0 < δ) : ∃ e s ε : ℝ, 0 < e ∧ e ≤ 1/20 ∧
    e/(2*V 0)+10*e ≤ δ ∧ 1 ≤ s ∧ e*s = 1 ∧ 0 < ε ∧ (1+s)*ε ≤ e*√(V 0) ∧ ε ≤ 1 ∧ ε ≤ δ := by
  have hC := value_pos
  have hc0 : 0 < √(V 0) := sqrt_pos.mpr hC
  obtain ⟨e,he,he1,he2⟩ : ∃ e > 0, e ≤ 1/20 ∧ e/(2*V 0)+10*e ≤ δ := by
    refine ⟨min (1/20) (δ/(1/(2*V 0)+10)),lt_min (by positivity) (by positivity),min_le_left _ _,?_⟩
    have h1 := min_le_right (1/20) (δ/(1/(2*V 0)+10))
    rw [le_div_iff₀ (by positivity)] at h1
    calc _ = min (1/20) (δ/(1/(2*V 0)+10))*(1/(2*V 0)+10) := by ring
      _ ≤ δ := h1
  have hs0 : 0 < 1/e := by positivity
  refine ⟨e,1/e,min (e*√(V 0)/(1+1/e)) (min 1 δ),he,he1,he2,?_,mul_one_div_cancel he.ne',
    lt_min (by positivity) (lt_min one_pos hδ),?_,
    (min_le_right _ _).trans (min_le_left _ _),(min_le_right _ _).trans (min_le_right _ _)⟩
  · rw [one_le_div he]; linarith
  · rw [← le_div_iff₀' (by positivity)]
    exact min_le_left _ _

/-- The conditions on q under which the family exists. -/
theorem family_large {δ : ℝ} (hδ : 0 < δ) : ∃ ε > 0, ∃ D : ℕ, ∀ m n d q : ℕ, 2 ≤ q → D ≤ d →
    0 < n → 0 < m → ((d+1:ℕ):ℝ)*q ≤ ε*m → (q:ℝ)^2 ≤ ε*√m → (q:ℝ)^(d-1)*√m ≤ ε*n →
      Family δ ((1+δ)/q) m n d := by
  have hC := value_pos
  have hC1 : V 0 < 1 := by have := x_pos 1; rw [x_one] at this; linarith
  have hc0 : 0 < √(V 0) := sqrt_pos.mpr hC
  have hc1 : √(V 0) ≤ 1 := sqrt_le_one.mpr hC1.le
  obtain ⟨e,s,ε,he,he1,he2,hs1,hes,hε,hε1,hε2,hε3⟩ := large_constants hδ
  obtain ⟨D₁,hD₁⟩ := eventually_atTop.mp (left_tendsto.eventually (ge_mem_nhds he))
  obtain ⟨D₂,hD₂⟩ := eventually_atTop.mp ((squeeze_zero (fun i => (gap_pos i).le) gap_small
    tendsto_one_div_add_atTop_nhds_zero_nat).eventually (ge_mem_nhds he))
  refine ⟨ε,hε,max (max D₁ D₂) 1,fun m n d q hq hd hn hm b1 b2 b3 => ?_⟩
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hpow : 1 ≤ (q:ℝ)^(d-1) := one_le_pow₀ (by linarith)
  have hd0 := (le_max_left _ _).trans hd
  have hd1 : 1 ≤ d := (le_max_right _ _).trans hd
  have hw0 : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hw2 : √(m:ℝ)^2 = m := sq_sqrt hm'.le
  have hc2 : √(V 0)^2 = V 0 := sq_sqrt hC.le
  have hroot : √(V 0*m) = √(V 0)*√m := sqrt_mul hC.le _
  obtain ⟨c1,c2,c3,c4,c5⟩ := large_numbers hc0 hc1 he hs1 hε hε1 hw0 hq' (Nat.cast_nonneg (d+1))
    hpow hn' (by rwa [hw2]) b2 b3
  rw [hw2] at c2 c3 c4 c5
  rw [hc2] at c3
  rw [← hroot] at c1 c3 c4 c5
  obtain ⟨hk,R,h1,h2,h3,h4⟩ := family_sized (n:=n) (m:=m) (d:=d) (q:=q) he he1 he2 hq hd1 hn hm
    (by linarith) hes.ge c1 c2 c3 c4 (hD₂ _ (by omega)) (hD₁ _ (by omega)) c5
  refine ⟨hk,_,R,h1,h2,h3,fun p hp => (h4 p hp).imp fun s h => h.trans ?_⟩
  have h6 : (q:ℝ)^d = (q:ℝ)^(d-1)*q := by rw [← pow_succ,Nat.sub_add_cancel hd1]
  rw [h6]
  exact large_extra hε hε2 hε3 (by linarith) hpow hn' b2 b3

/-- The best prediction limits every family. -/
theorem family_letters {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ δ > 0, ∀ m n d : ℕ, 0 < n → 2 ≤ d →
    ∀ κ, Family δ κ m n d → (1-ε)/letters m n d ≤ κ := by
  classical
  obtain ⟨δ,hδ,h⟩ := extreme_predict hε hε1
  refine ⟨δ,hδ,fun m n d hn h2 κ ⟨hk,S,R,h1,h3,_,h4⟩ => ?_⟩
  have : NeZero m := ⟨by omega⟩
  obtain ⟨s₀,-⟩ := h4 (fun T => if T = ∅ then 1 else 0)
    ⟨fun T => by dsimp only; split <;> norm_num,by simp⟩
  have hlaw := split_law (d:=d) hn hk (R s₀)
  obtain ⟨s,hs⟩ := h4 (fun T => ∑ x : Fin (d+1) → Fin m with univ.image x = T, split hk d (R s₀) x)
    ⟨fun T => sum_nonneg fun x _ => hlaw.1 x,by rw [sum_fiberwise univ fun x => univ.image x]; exact hlaw.2⟩
  refine le_trans ?_ hs
  refine ((h m n d inferInstance hn h2 hk (R s) (h3 s)).1).trans ?_
  rw [split_tables hk h2 (by omega) (h1 s s₀)]
  refine (overlap_map (fun x : Fin (d+1) → Fin m => univ.image x) _ _).trans (le_of_eq ?_)
  unfold overlap
  exact sum_congr rfl fun T _ => by rw [sets_map]

section
variable {ι : Type} {l : Filter ι} {m n d : ι → ℕ}

theorem letters_pow {m n d : ℕ} (hn : 0 < n) (hm : 0 < m) (hd : 2 ≤ d) :
    letters m n d^(d-1) = typical m n := by
  have ht := typical_pos (m:=m) hn hm
  have h1 : (d:ℝ)-1 = ((d-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega)]; simp
  rw [letters,h1,← rpow_natCast,← rpow_mul ht.le,one_div_mul_cancel,rpow_one]
  exact Nat.cast_ne_zero.mpr (by omega)

theorem root_grows (hd : Tendsto d l atTop) (hdm : ∀ᶠ i in l, d i < m i) :
    Tendsto (fun i => √(m i:ℝ)) l atTop := by
  have h1 : Tendsto (fun i => (m i:ℝ)) l atTop := by
    refine tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono' l ?_ hd)
    filter_upwards [hdm] with i h using h.le
  exact tendsto_sqrt_atTop.comp h1

/-- For a fixed alphabet the conditions hold as soon as the classes are much larger. -/
theorem family_fixed (hd : Tendsto d l atTop) (hdm : ∀ᶠ i in l, d i < m i)
    (hs : Tendsto (fun i => (d i:ℝ)/m i) l (𝓝 0)) (hn : ∀ᶠ i in l, 0 < n i) {q : ℕ} (hq : 2 ≤ q)
    (hqn : Tendsto (fun i => (q:ℝ)^(d i-1)*√(m i:ℝ)/n i) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, Family δ ((1+δ)/q) (m i) (n i) (d i) := by
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  obtain ⟨ε,hε,D,h⟩ := family_large hδ
  filter_upwards [hdm,hn,hd.eventually_ge_atTop (max D 1),
    hs.eventually (ge_mem_nhds (show 0 < ε/(2*q) by positivity)),
    (root_grows hd hdm).eventually_ge_atTop ((q:ℝ)^2/ε),hqn.eventually (ge_mem_nhds hε)]
    with i h1 h2 h3 h4 h5 h6
  have hm' : (0:ℝ) < m i := Nat.cast_pos.mpr (by omega)
  have hn' : (0:ℝ) < n i := Nat.cast_pos.mpr h2
  have hd1 : (1:ℝ) ≤ d i := by exact_mod_cast (le_max_right _ _).trans h3
  refine h (m i) (n i) (d i) q hq ((le_max_left _ _).trans h3) h2 (by omega) ?_ ?_ ?_
  · rw [div_le_div_iff₀ hm' (by positivity)] at h4
    push_cast
    nlinarith
  · rwa [div_le_iff₀' hε] at h5
  · rwa [div_le_iff₀ hn'] at h6

/-- The threshold: such families exist with errors tending to zero if and only if b → ∞. -/
theorem separation_iff (hd : Tendsto d l atTop) (hdm : ∀ᶠ i in l, d i < m i)
    (hs : Tendsto (fun i => (d i:ℝ)/m i) l (𝓝 0)) (hn : ∀ᶠ i in l, 0 < n i) :
    (∀ δ > 0, ∀ᶠ i in l, Family δ δ (m i) (n i) (d i)) ↔
      Tendsto (fun i => letters (m i) (n i) (d i)) l atTop := by
  have hC := value_pos
  constructor
  · intro h
    refine tendsto_atTop.mpr fun B => ?_
    obtain ⟨δ,hδ,h1⟩ := family_letters (ε:=1/2) (by norm_num) (by norm_num)
    have hB : 0 < min δ (1/(2*(|B|+1))) := lt_min hδ (by positivity)
    filter_upwards [h _ hB,hn,hdm,hd.eventually_ge_atTop 2] with i h2 h3 h4 h5
    have h6 := h1 _ _ _ h3 h5 _ (h2.mono (min_le_left _ _) (min_le_right _ _))
    have hb : 0 < letters (m i) (n i) (d i) := rpow_pos_of_pos (typical_pos h3 (by omega)) _
    rw [div_le_div_iff₀ hb (by positivity)] at h6
    have := le_abs_self B
    linarith
  · intro h δ hδ
    obtain ⟨q,hq⟩ := exists_nat_gt (2+(1+δ)/δ)
    have h0 : 0 < (1+δ)/δ := by positivity
    have hq2 : 2 ≤ q := by
      have : (2:ℝ) < q := by linarith
      exact_mod_cast this.le
    have hq0 : (0:ℝ) < q := by linarith
    have hκ : (1+δ)/q ≤ δ := by
      rw [div_le_iff₀ hq0]
      have h1 : (1+δ)/δ ≤ q := by linarith
      rwa [div_le_iff₀' hδ] at h1
    refine (family_fixed hd hdm hs hn hq2 ?_ hδ).mono fun i h => h.mono le_rfl hκ
    have hlim : Tendsto (fun i => 1/(2*√(V 0))*(1/2:ℝ)^(d i-1)) l (𝓝 0) := by
      have h1 : Tendsto (fun i => d i-1) l atTop := (tendsto_sub_atTop_nat 1).comp hd
      have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
        (by norm_num)).comp h1).const_mul (1/(2*√(V 0)))
      rwa [mul_zero] at h2
    refine squeeze_zero' (.of_forall fun i => by positivity) ?_ hlim
    filter_upwards [h.eventually_ge_atTop (2*q),hn,hdm,hd.eventually_ge_atTop 2] with i h1 h2 h3 h4
    have hm' : (0:ℝ) < m i := Nat.cast_pos.mpr (by omega)
    have hn' : (0:ℝ) < n i := Nat.cast_pos.mpr h2
    have h5 : (2*(q:ℝ))^(d i-1) ≤ typical (m i) (n i) := by
      rw [← letters_pow h2 (by omega) h4]
      exact pow_le_pow_left₀ (by positivity) h1 _
    rw [typical,sqrt_mul hC.le,mul_pow] at h5
    have hw : 0 < √(m i:ℝ) := sqrt_pos.mpr hm'
    have hc : 0 < √(V 0) := sqrt_pos.mpr hC
    rw [le_div_iff₀ (by positivity)] at h5
    rw [div_le_iff₀ hn',one_div_pow]
    have h6 : (0:ℝ) < 2^(d i-1) := by positivity
    have h7 : 1/(2*√(V 0))*(1/2^(d i-1))*(n i:ℝ) = n i/(2*√(V 0)*2^(d i-1)) := by field_simp
    rw [h7,le_div_iff₀ (by positivity)]
    linarith

/-- The overlap 1/b is best possible when b → ∞, b² = o(√m) and bd = o(m). -/
theorem separation_sharp (hd : Tendsto d l atTop) (hdm : ∀ᶠ i in l, d i < m i)
    (hn : ∀ᶠ i in l, 0 < n i) (hb : Tendsto (fun i => letters (m i) (n i) (d i)) l atTop)
    (hb1 : Tendsto (fun i => letters (m i) (n i) (d i)^2/√(m i:ℝ)) l (𝓝 0))
    (hb2 : Tendsto (fun i => letters (m i) (n i) (d i)*d i/m i) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, Family δ ((1+δ)/letters (m i) (n i) (d i)) (m i) (n i) (d i) := by
  have hC := value_pos
  obtain ⟨τ,hτ,hτ1,hτ2⟩ : ∃ τ > 0, τ < 1 ∧ (1+τ)/(1-τ) ≤ 1+δ := by
    refine ⟨min (1/2) (δ/4),lt_min (by norm_num) (by positivity),
      (min_le_left _ _).trans_lt (by norm_num),?_⟩
    have h1 := min_le_left (1/2) (δ/4)
    have h2 := min_le_right (1/2) (δ/4)
    have h3 : 0 < min (1/2) (δ/4) := lt_min (by norm_num) (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hτδ : τ ≤ δ := by
    rw [div_le_iff₀ (by linarith)] at hτ2
    nlinarith
  obtain ⟨ε,hε,D,h⟩ := family_large hτ
  have hroot : Tendsto (fun i => √(d i:ℝ)) l atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hd)
  have hexp : Tendsto (fun i => exp (-(1/√(d i:ℝ)))) l (𝓝 1) := by
    have h1 := (continuous_exp.tendsto _).comp ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hroot).neg
    rwa [neg_zero,exp_zero] at h1
  have hdecay : Tendsto (fun i => 1/(2*√(V 0))*exp (-(√(d i:ℝ)/2))) l (𝓝 0) := by
    have h1 := (tendsto_exp_neg_atTop_nhds_zero.comp (hroot.atTop_div_const two_pos)).const_mul
      (1/(2*√(V 0)))
    rwa [mul_zero] at h1
  filter_upwards [hdm,hn,hd.eventually_ge_atTop (max D 2),hb.eventually_ge_atTop (max 8 (4/τ)),
    hb1.eventually (ge_mem_nhds hε),hb2.eventually (ge_mem_nhds (half_pos hε)),
    hexp.eventually (lt_mem_nhds (show 1-τ/2 < 1 by linarith)),hdecay.eventually (ge_mem_nhds hε)]
    with i h1 h2 h3 h4 h5 h6 h7 h8
  have hd2 : 2 ≤ d i := (le_max_right _ _).trans h3
  have hm' : (0:ℝ) < m i := Nat.cast_pos.mpr (by omega)
  have hn' : (0:ℝ) < n i := Nat.cast_pos.mpr h2
  have hd' : (2:ℝ) ≤ d i := by exact_mod_cast hd2
  have hpow := letters_pow (m:=m i) h2 (by omega) hd2
  generalize letters (m i) (n i) (d i) = b at h4 h5 h6 hpow ⊢
  have hb8 : 8 ≤ b := (le_max_left _ _).trans h4
  have hbτ : 4 ≤ τ*b := by have := (le_max_right _ _).trans h4; rwa [div_le_iff₀' hτ] at this
  have hb0 : 0 < b := by linarith
  obtain ⟨E,hE⟩ : ∃ E, E = exp (-(1/√(d i:ℝ))) := ⟨_,rfl⟩
  rw [← hE] at h7
  have hE0 : 0 < E := by rw [hE]; exact exp_pos _
  have hE1 : E ≤ 1 := by
    have h9 : 0 ≤ 1/√(d i:ℝ) := by positivity
    rw [hE]
    exact exp_le_one_iff.mpr (by linarith)
  obtain ⟨q,hq⟩ : ∃ q, q = ⌊b*E⌋₊ := ⟨_,rfl⟩
  have hq1 : (q:ℝ) ≤ b*E := by rw [hq]; exact Nat.floor_le (by positivity)
  have hq2 : (1-τ)*b ≤ q := by
    have h9 : b*E < q+1 := by rw [hq]; exact Nat.lt_floor_add_one _
    have h10 : (1-τ/2)*b ≤ b*E := by rw [mul_comm b E]; exact mul_le_mul_of_nonneg_right h7.le hb0.le
    linarith
  have hqb : (q:ℝ) ≤ b := hq1.trans (mul_le_of_le_one_right hb0.le hE1)
  have hq3 : 2 ≤ q := by
    have h9 : b*E < q+1 := by rw [hq]; exact Nat.lt_floor_add_one _
    have h10 : b*(1/2) ≤ b*E := mul_le_mul_of_nonneg_left (by linarith) hb0.le
    have h11 : (2:ℝ) < q := by linarith
    exact_mod_cast h11.le
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hw : 0 < √(m i:ℝ) := sqrt_pos.mpr hm'
  refine (h (m i) (n i) (d i) q hq3 ((le_max_left _ _).trans h3) h2 (by omega) ?_ ?_ ?_).mono hτδ ?_
  · rw [div_le_iff₀ hm'] at h6
    push_cast
    calc ((d i:ℝ)+1)*q ≤ (2*d i)*b := mul_le_mul (by linarith) hqb hq0.le (by positivity)
      _ ≤ _ := by linarith
  · rw [div_le_iff₀ hw] at h5
    exact (pow_le_pow_left₀ hq0.le hqb 2).trans h5
  · have h9 : (q:ℝ)^(d i-1) ≤ typical (m i) (n i)*exp (-(√(d i:ℝ)/2)) := by
      calc (q:ℝ)^(d i-1) ≤ (b*E)^(d i-1) := pow_le_pow_left₀ hq0.le hq1 _
        _ = typical (m i) (n i)*E^(d i-1) := by rw [mul_pow,hpow]
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ (typical_pos h2 (by omega)).le
            rw [hE,← exp_nat_mul]
            refine exp_le_exp.mpr ?_
            have hr : 0 < √(d i:ℝ) := sqrt_pos.mpr (by linarith)
            have hr2 : √(d i:ℝ)*√(d i:ℝ) = d i := mul_self_sqrt (by linarith)
            rw [mul_neg,neg_le_neg_iff,mul_one_div,le_div_iff₀ hr,Nat.cast_sub (by omega)]
            push_cast
            nlinarith
    have hc : 0 < √(V 0) := sqrt_pos.mpr hC
    calc (q:ℝ)^(d i-1)*√(m i:ℝ) ≤ typical (m i) (n i)*exp (-(√(d i:ℝ)/2))*√(m i:ℝ) :=
          mul_le_mul_of_nonneg_right h9 hw.le
      _ = 1/(2*√(V 0))*exp (-(√(d i:ℝ)/2))*n i := by
          rw [typical,sqrt_mul hC.le]; field_simp
      _ ≤ ε*n i := mul_le_mul_of_nonneg_right h8 hn'.le
  · rw [div_le_div_iff₀ hq0 hb0]
    have h9 : 1+τ ≤ (1+δ)*(1-τ) := by rwa [div_le_iff₀ (by linarith)] at hτ2
    calc (1+τ)*b ≤ (1+δ)*(1-τ)*b := mul_le_mul_of_nonneg_right h9 hb0.le
      _ = (1+δ)*((1-τ)*b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq2 (by positivity)

/-- The overlap is also best possible when b tends to a fixed integer q ≥ 2. -/
theorem separation_fixed (hd : Tendsto d l atTop) (hdm : ∀ᶠ i in l, d i < m i)
    (hs : Tendsto (fun i => (d i:ℝ)/m i) l (𝓝 0)) (hn : ∀ᶠ i in l, 0 < n i) {q : ℕ} (hq : 2 ≤ q)
    (hqn : Tendsto (fun i => (q:ℝ)^(d i-1)*√(m i:ℝ)/n i) l (𝓝 0))
    (hb : Tendsto (fun i => letters (m i) (n i) (d i)) l (𝓝 q)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, Family δ ((1+δ)/letters (m i) (n i) (d i)) (m i) (n i) (d i) := by
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have h2 : 0 < δ/2 := half_pos hδ
  have h3 : (q:ℝ) < q*((1+δ)/(1+δ/2)) := by
    refine lt_mul_of_one_lt_right hq0 ?_
    rw [one_lt_div (by positivity)]; linarith
  filter_upwards [family_fixed hd hdm hs hn hq hqn h2,hb.eventually (gt_mem_nhds h3),
    hb.eventually (lt_mem_nhds hq0)] with i h4 h5 h6
  refine h4.mono (by linarith) ?_
  rw [div_le_div_iff₀ hq0 h6]
  rw [mul_div_assoc',lt_div_iff₀ (by positivity)] at h5
  linarith

end

#print axioms JointRanks.Predict.family_large
#print axioms JointRanks.Predict.separation_iff
#print axioms JointRanks.Predict.separation_sharp
#print axioms JointRanks.Predict.separation_fixed
end JointRanks.Predict
