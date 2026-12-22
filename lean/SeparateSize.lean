import Separation

/-! The sizes of the groups for the family of electorates, and the resulting constants. The
scale Λ is √(Cm), so the largest cost of known ballots is about 2Λ. -/
noncomputable section
namespace JointRanks.Predict
open Finset Real Filter Topology JointRanks.Reading JointRanks.Rankings JointRanks.Stationary
open JointRanks.Templates (soloFactors solo solo_below tail_gap optimal_sum gap_antitone x_antitone
  left_le_one gap_small x_le_one)
variable {m n d q : ℕ}

/-- Group sizes that are multiples of q and slightly above s plus the scaled gaps. -/
theorem group_sizes (hq : 0 < q) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (k : ℕ) :
    ∃ g : Fin k → ℕ, (∀ i, 0 < g i) ∧ (∀ i : Fin k, σ*gap i.val+s ≤ q*g i) ∧
      ∀ i : Fin k, (q*g i:ℝ) ≤ σ*gap i.val+(s+q) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have h0 (i : Fin k) : 0 < (σ*gap i.val+s)/q := by have := gap_pos i.val; positivity
  refine ⟨fun i => ⌈(σ*gap i.val+s)/q⌉₊,fun i => Nat.ceil_pos.mpr (h0 i),fun i => ?_,fun i => ?_⟩
  · rw [← div_le_iff₀' hq']; exact Nat.le_ceil _
  · have h1 := (Nat.ceil_lt_add_one (h0 i).le).le
    have h2 := mul_le_mul_of_nonneg_left h1 hq'.le
    rw [mul_add,mul_div_cancel₀ _ hq'.ne'] at h2
    linarith

theorem later_list (k : ℕ) (i : Fin k) : later (fun j : Fin k => x (j.val+1)) i = gap i.val-gap k := by
  rw [← tail_gap i.isLt.le]
  have h : later (fun j : Fin k => x (j.val+1)) i =
      ∑ j : Fin k, if i.val ≤ j.val then x (j.val+1)/((j.val:ℝ)+1) else 0 := rfl
  rw [h,← sum_range fun j => if i.val ≤ j then x (j+1)/((j:ℝ)+1) else 0,← sum_filter]
  refine sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  simp only [mem_filter,mem_range,mem_Ico]; omega

theorem gain_list (k : ℕ) : Rankings.gain (fun j : Fin k => x (j.val+1)) = 2*V 0-gap k := by
  rw [← gap_zero,← tail_gap (Nat.zero_le k),← range_eq_Ico,sum_range]
  rfl

/-- The arithmetic of the lower bound. -/
theorem hard_number {C Λ ε ω δ G m : ℝ} (hC : 0 < C) (_hΛ : 0 < Λ) (hm : Λ^2 = C*m) (hε : 0 < ε)
    (hδ : ε/(2*C)+10*ε ≤ δ) (hω : ω = (1+10*ε)*Λ/m) (hm0 : 0 < m) (hG : G ≤ ε) :
    (1-δ)*(2*Λ)*ω ≤ 2*C-G := by
  have h1 : (1-δ)*(2*Λ)*ω = (1-δ)*(1+10*ε)*(2*C) := by
    rw [hω]; field_simp; rw [hm]; ring
  rw [h1]
  have h2 : (1-δ)*(1+10*ε) ≤ 1-ε/(2*C) := by
    have h3 : 0 ≤ ε/(2*C) := by positivity
    have h4 : 0 ≤ δ := by linarith
    nlinarith [mul_nonneg h4 hε.le]
  calc _ ≤ (1-ε/(2*C))*(2*C) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2*C-ε := by field_simp
    _ ≤ _ := by linarith

theorem solo_nonempty (hm : 0 < m) (hn : 0 < n) (R : Fin n → Ballot m) : (soloFactors R).Nonempty := by
  obtain ⟨h0,q,h1,_,h3⟩ := sized_nonempty hm hn (∅ : Set (Ballot m → ℤ))
  exact ⟨m,h0,q R,h1 R,h3 R⟩

theorem gap_one (i : ℕ) : gap i ≤ 1 := (gap_small i).trans (by
  rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) i])

/-- What the group sizes q·g satisfy at the scale Λ, with an extra count T per name. -/
structure Sizes (m n d q f : ℕ) (g : Fin (d+1) → ℕ) (ε s Λ T : ℝ) : Prop where
  pos : ∀ i, 0 < (q*g i:ℝ)
  long : ∀ i, s ≤ (q*g i:ℝ)
  even : ∀ i : Fin (d+1), n/(q*g i:ℝ)*gap i.val ≤ n*(Λ/m)
  extra : T ≤ n*(ε*(Λ/m))
  paid : ∑ i : Fin (d+1), x (i.val+1)*(q*g i:ℝ) ≤ (1+ε)*Λ
  room : (1-3*ε)*m ≤ ((d+1+f:ℕ):ℝ)

section
variable {f : ℕ} {g : Fin (d+1) → ℕ} {ε δ s Λ T : ℝ}

/-- The filler columns. -/
theorem Sizes.filler (h : Sizes m n d q f g ε s Λ T) (hε : 0 < ε) (hε1 : ε ≤ 1/20) (hm : 0 < m)
    (hΛ : 0 < Λ) (ha : Λ/m ≤ ε) {D : ℝ}
    (hD : D = (∑ i : Fin (d+1), x (i.val+1)*(q*g i:ℝ))/((d+1+f:ℕ):ℝ)) :
    0 ≤ D ∧ D ≤ (1+10*ε)*(Λ/m) ∧ D ≤ 1 := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : 0 < 1-3*ε := by linarith
  have hr : (1+ε)/(1-3*ε) ≤ 1+10*ε := by
    rw [div_le_iff₀ h1]; nlinarith
  have hΛm : 0 < Λ/m := by positivity
  have h2 : 0 ≤ ∑ i : Fin (d+1), x (i.val+1)*(q*g i:ℝ) :=
    sum_nonneg fun i _ => (mul_pos (x_pos _) (h.pos i)).le
  have h3 : D ≤ (1+10*ε)*(Λ/m) := by
    rw [hD]
    refine (div_le_div₀ (by positivity) h.paid (mul_pos h1 hm') h.room).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hr hΛm.le)
    have := h1.ne'
    field_simp
  refine ⟨by rw [hD]; positivity,h3,h3.trans ?_⟩
  nlinarith

/-- The columns of the group names. -/
theorem Sizes.column (h : Sizes m n d q f g ε s Λ T) (hε : 0 < ε) (hε1 : ε ≤ 1/20) (hm : 0 < m)
    (hn : 0 < n) (hΛ : 0 < Λ) (hs1 : 1 ≤ ε*s) (hT : 0 ≤ T) {D : ℝ} (hD0 : 0 ≤ D)
    (hD1 : D ≤ (1+10*ε)*(Λ/m)) (hD2 : D ≤ 1) (i : Fin (d+1)) :
    (n/(q*g i:ℝ)+T)*(gap i.val-gap (d+1)+D) ≤ n*((1+10*ε)*(Λ/m)) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hΛm : 0 < Λ/m := by positivity
  have h0 := gap_pos (d+1)
  have hi := gap_pos i.val
  have h1 := h.pos i
  have h2 : n/(q*g i:ℝ)*D ≤ n*(ε*D) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ h1]
    have h4 : 1 ≤ ε*(q*g i) := hs1.trans (mul_le_mul_of_nonneg_left (h.long i) hε.le)
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hn'.le hD0)
    linarith
  have h3 : T*(gap i.val+D) ≤ n*(ε*(Λ/m))*2 :=
    mul_le_mul h.extra (by linarith [gap_one i.val]) (by positivity) (by positivity)
  have h4 : (n/(q*g i:ℝ)+T)*(gap i.val-gap (d+1)+D) ≤ (n/(q*g i:ℝ)+T)*(gap i.val+D) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : ε*D ≤ ε*(2*(Λ/m)) := mul_le_mul_of_nonneg_left (hD1.trans
    (mul_le_mul_of_nonneg_right (by linarith) hΛm.le)) hε.le
  have h6 := mul_le_mul_of_nonneg_left h5 hn'.le
  have h7 := h.even i
  have h8 : 0 ≤ (n:ℝ)*(ε*(Λ/m)) := by positivity
  have h9 : (n/(q*g i:ℝ)+T)*(gap i.val+D) =
    n/(q*g i:ℝ)*gap i.val+n/(q*g i:ℝ)*D+T*(gap i.val+D) := by ring
  have h10 : (n:ℝ)*((1+10*ε)*(Λ/m)) = n*(Λ/m)+10*(n*(ε*(Λ/m))) := by ring
  have h11 : (n:ℝ)*(ε*(2*(Λ/m))) = 2*(n*(ε*(Λ/m))) := by ring
  rw [h9] at h4
  rw [h10]
  rw [h11] at h6
  linarith

/-- The shortfalls of the common lottery. -/
theorem Sizes.charge (h : Sizes m n d q f g ε s Λ T) (hε : 0 < ε) (hm : 0 < m) (hn : 0 < n)
    (hΛ : 0 < Λ) (hT : 0 ≤ T) {Y : ℝ} (hY : Y = 1-left (d+1)) (hY0 : 0 < Y) (i : Fin (d+1)) :
    (n/(q*g i:ℝ)+T)*((1-∑ j : Fin (d+1), if j ≤ i then x (j.val+1)/Y else 0)/((i.val:ℝ)+1)) ≤
      n*((1+ε)*(Λ/m)) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hYle : Y ≤ 1 := by rw [hY]; linarith [left_pos (d+1)]
  have h2 : ∑ j : Fin (d+1), (if j ≤ i then x (j.val+1)/Y else 0) = (1-left (i.val+1))/Y := by
    have h3 : ∑ j : Fin (d+1), (if j ≤ i then x (j.val+1)/Y else 0) =
        ∑ j ∈ range (d+1), if j ≤ i.val then x (j+1)/Y else 0 := by rw [sum_range]; rfl
    rw [h3,← sum_filter]
    have h4 : (range (d+1)).filter (fun j => j ≤ i.val) = range (i.val+1) := by
      ext j; have := i.isLt; simp only [mem_filter,mem_range]; omega
    rw [h4,← sum_div]; unfold left; ring
  have h3 : (1-(1-left (i.val+1))/Y)/((i.val:ℝ)+1) ≤ gap i.val := by
    rw [div_le_iff₀ (by positivity),mul_comm,← left_gap]
    have h5 : 1-left (i.val+1) ≤ (1-left (i.val+1))/Y := by
      rw [le_div_iff₀ hY0]
      exact mul_le_of_le_one_right (sub_nonneg.mpr (left_le_one _)) hYle
    linarith
  rw [h2]
  have h1 := h.pos i
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  have h5 := mul_le_mul h.extra (gap_one i.val) (gap_pos _).le (by positivity)
  have h6 : (n/(q*g i:ℝ)+T)*gap i.val = n/(q*g i:ℝ)*gap i.val+T*gap i.val := by ring
  have h7 : (n:ℝ)*((1+ε)*(Λ/m)) = n*(Λ/m)+n*(ε*(Λ/m)) := by ring
  rw [h6,h7]
  linarith [h.even i]

/-- The total mass of the common lottery before it is normalized. -/
theorem Sizes.total (h : Sizes m n d q f g ε s Λ T) (hε : 0 < ε) (hε1 : ε ≤ 1/20) (hm : 0 < m)
    (hΛ : 0 < Λ) (hδ : 10*ε ≤ δ) {Y : ℝ} (hY1 : 1-ε ≤ Y) (hY0 : 0 < Y) :
    (∑ i : Fin (d+1), x (i.val+1)*(q*g i:ℝ))/Y+m*((1+ε)*(Λ/m)) ≤ (1+δ)*(2*Λ) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h6 : (∑ i : Fin (d+1), x (i.val+1)*(q*g i:ℝ))/Y ≤ (1+4*ε)*Λ := by
    rw [div_le_iff₀ hY0]
    refine h.paid.trans ?_
    have h7 : 1+ε ≤ (1+4*ε)*Y := by nlinarith
    have := mul_le_mul_of_nonneg_right h7 hΛ.le
    linarith
  have h7 : (m:ℝ)*((1+ε)*(Λ/m)) = (1+ε)*Λ := by field_simp
  have h8 := mul_le_mul_of_nonneg_right hδ hΛ.le
  have h9 : 0 < ε*Λ := by positivity
  rw [h7]
  linarith

end

/-- Group sizes with these properties. -/
theorem sizes_exist {ε s : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/20) (hq : 2 ≤ q) (hm : 0 < m) (hs : 0 < s)
    (a1 : s+q ≤ ε*√(V 0*m)) (a2 : ((d+1:ℕ):ℝ)*(s+q) ≤ ε*m) (a3 : √(V 0*m) ≤ ε*(V 0*m))
    (a4 : ((q:ℝ)^(d-1)+1)*m ≤ ε*√(V 0*m)*n) :
    ∃ g : Fin (d+1) → ℕ, (∀ i, 0 < g i) ∧ ∑ i, q*g i ≤ m ∧ d+1 ≤ ∑ i, q*g i ∧
      Sizes m n d q (m-∑ i, q*g i) g ε s √(V 0*m) ((q:ℝ)^(d-1)+1) := by
  have hC := value_pos
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hΛ : 0 < √(V 0*m) := sqrt_pos.mpr (by positivity)
  have hΛ2 : √(V 0*m)^2 = V 0*m := sq_sqrt (by positivity)
  generalize √(V 0*m) = Λ at *
  obtain ⟨g,hg0,hg1,hg2⟩ := group_sizes (q:=q) (by omega) (σ:=Λ/V 0) (by positivity) hs (d+1)
  have hN : ((∑ i, q*g i:ℕ):ℝ) ≤ 3*ε*m := by
    push_cast
    calc ∑ i, (q*g i:ℝ) ≤ ∑ i : Fin (d+1), (Λ/V 0*gap i.val+(s+q)) := sum_le_sum fun i _ => hg2 i
      _ = Λ/V 0*∑ i ∈ range (d+1), gap i+((d+1:ℕ):ℝ)*(s+q) := by
          rw [sum_add_distrib,← mul_sum,sum_range,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ Λ/V 0*2+ε*m := by gcongr; exact gap_total _
      _ ≤ _ := by
          have : Λ/V 0 ≤ ε*m := by rw [div_le_iff₀ hC]; linarith
          linarith
  have hNm : ∑ i, q*g i ≤ m := by
    have h1 : 3*ε*m ≤ 1*m := mul_le_mul_of_nonneg_right (by linarith) hm'.le
    have : ((∑ i, q*g i:ℕ):ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hkN : d+1 ≤ ∑ i, q*g i := by
    calc d+1 = ∑ _i : Fin (d+1), 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nat.mul_pos (by omega) (hg0 i)
  have hpos (i) : 0 < (q*g i:ℝ) := mul_pos hq' (Nat.cast_pos.mpr (hg0 i))
  refine ⟨g,hg0,hNm,hkN,hpos,fun i => ?_,fun i => ?_,?_,?_,?_⟩
  · have := gap_pos i.val
    have : 0 < Λ/V 0*gap i.val := by positivity
    linarith [hg1 i]
  · have h1 := gap_pos i.val
    have h2 : Λ/V 0*gap i.val ≤ q*g i := by linarith [hg1 i]
    rw [div_mul_eq_mul_div,div_le_iff₀ (hpos i)]
    have h3 : gap i.val = Λ/m*(Λ/V 0*gap i.val) := by
      have : Λ/m*(Λ/V 0) = 1 := by field_simp; rw [hΛ2]; ring
      rw [← mul_assoc,this,one_mul]
    calc (n:ℝ)*gap i.val = n*(Λ/m*(Λ/V 0*gap i.val)) := by rw [← h3]
      _ ≤ n*(Λ/m*(q*g i)) := by gcongr
      _ = _ := by ring
  · rw [show (n:ℝ)*(ε*(Λ/m)) = ε*Λ*n/m by ring,le_div_iff₀ hm']; exact a4
  · calc _ ≤ ∑ i : Fin (d+1), (Λ/V 0*(x (i.val+1)*gap i.val)+(s+q)*x (i.val+1)) := by
          refine sum_le_sum fun i _ => ?_
          have := mul_le_mul_of_nonneg_left (hg2 i) (x_pos (i.val+1)).le
          linarith
      _ = Λ/V 0*∑ i ∈ range (d+1), x (i+1)*gap i+(s+q)*∑ i ∈ range (d+1), x (i+1) := by
          rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range,sum_range fun i => x (i+1)]
      _ ≤ Λ/V 0*V 0+(s+q)*1 := by
          have h1 : ∑ i ∈ range (d+1), x (i+1) ≤ 1 := by
            have := (left_pos (d+1)).le; unfold left at this; linarith
          gcongr
          exact paid_total _
      _ ≤ _ := by rw [div_mul_cancel₀ _ hC.ne']; linarith
  · rw [Nat.cast_add,Nat.cast_sub hNm]
    have : (0:ℝ) ≤ ((d+1:ℕ):ℝ) := Nat.cast_nonneg _
    linarith

/-- A family for one choice of the parameters. -/
theorem family_sized {ε δ s : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1/20) (hδ1 : ε/(2*V 0)+10*ε ≤ δ)
    (hq : 2 ≤ q) (hd : 1 ≤ d) (hn : 0 < n) (hm : 0 < m) (hs : 0 < s) (hs1 : 1 ≤ ε*s)
    (a1 : s+q ≤ ε*√(V 0*m)) (a2 : ((d+1:ℕ):ℝ)*(s+q) ≤ ε*m) (a3 : √(V 0*m) ≤ ε*(V 0*m))
    (a4 : ((q:ℝ)^(d-1)+1)*m ≤ ε*√(V 0*m)*n) (a5 : gap (d+1) ≤ ε) (a6 : left (d+1) ≤ ε)
    (a7 : √(V 0*m) ≤ ε*m) :
    ∃ hk : d+1 ≤ m, ∃ R : ZMod q → Fin n → Ballot m,
      (∀ s s', Agree (tableStats m d) (R s) (R s')) ∧
      (∀ s, (1-δ)*(2*√(V 0*m)) ≤ solo (R s)) ∧
      (∃ l : Fin m → ℝ, Reading.lottery l ∧ ∀ s, ∀ Q : Fin n → Ballot m,
        Agree (tableStats m d) (R s) Q → ∀ u : Fin n → Fin m → ℝ, (∀ v, agrees (Q v) (u v)) →
          ∀ a, welfare u a ≤ (1+δ)*(2*√(V 0*m))*∑ c, l c*welfare u c) ∧
      ∀ p : Finset (Fin m) → ℝ, Law p →
        ∃ s, overlap p (sets hk (R s)) ≤ 1/(q:ℝ)+(q:ℝ)^d/n := by
  have hC := value_pos
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨g,hg0,hNm,hkN,h⟩ := sizes_exist (n:=n) hε hε1 hq hm hs a1 a2 a3 a4
  have hΛ : 0 < √(V 0*m) := sqrt_pos.mpr (by positivity)
  have hΛ2 : √(V 0*m)^2 = V 0*m := sq_sqrt (by positivity)
  have hk : d+1 ≤ m := hkN.trans hNm
  obtain ⟨R,hR1,hR2,hR3,hR4⟩ := family_exists hq hd hn g hg0 (f:=m-∑ i, q*g i)
    (Nat.add_sub_cancel' hNm) hk (by omega)
  have hT0 : 0 ≤ (q:ℝ)^(d-1)+1 := by positivity
  generalize (q:ℝ)^(d-1)+1 = T at h hR2 hR3 hT0
  have ha : √(V 0*m)/m ≤ ε := by rw [div_le_iff₀ hm']; exact a7
  clear a1 a2 a3 a4 a7
  generalize √(V 0*m) = Λ at h hΛ hΛ2 ha ⊢
  refine ⟨hk,R,hR1,fun a => ?_,?_,hR4⟩
  · obtain ⟨hD0,hD1,hD2⟩ := h.filler hε hε1 hm hΛ ha rfl
    refine le_csInf (solo_nonempty hm hn (R a)) fun F hF => ?_
    have h1 := hR2 a (fun i => x (i.val+1)) (fun i => (x_pos _).le) F hF (n*((1+10*ε)*(Λ/m)))
      (mul_le_mul_of_nonneg_left hD1 hn'.le) fun i => by
        rw [later_list]; exact h.column hε hε1 hm hn hΛ hs1 hT0 hD0 hD1 hD2 i
    rw [gain_list] at h1
    have h2 : 2*V 0-gap (d+1) ≤ F*((1+10*ε)*(Λ/m)) := by
      refine le_of_mul_le_mul_left (a:=(n:ℝ)) ?_ hn'
      linarith
    have h3 := hard_number (ω:=(1+10*ε)*(Λ/m)) hC hΛ hΛ2 hε hδ1 (by ring) hm' a5
    exact le_of_mul_le_mul_right (h3.trans h2) (by positivity)
  · obtain ⟨Y,hY⟩ : ∃ Y, Y = 1-left (d+1) := ⟨_,rfl⟩
    have hY1 : 1-ε ≤ Y := by rw [hY]; linarith
    have hY0 : 0 < Y := by linarith
    have hYs : ∑ i : Fin (d+1), x (i.val+1) = Y := by
      rw [hY,← sum_range fun i => x (i+1)]; unfold left; ring
    have h4 : ∑ i : Fin (d+1), x (i.val+1)/Y*(q*g i:ℝ) =
        (∑ i : Fin (d+1), x (i.val+1)*(q*g i:ℝ))/Y := by
      rw [sum_div]; exact sum_congr rfl fun i _ => by ring
    have hpay0 : 0 < ∑ i : Fin (d+1), x (i.val+1)*(q*g i:ℝ) :=
      sum_pos (fun i _ => mul_pos (x_pos _) (h.pos i)) ⟨0,mem_univ _⟩
    obtain ⟨l,hl,h1⟩ := hR3 (fun i => x (i.val+1)/Y) (fun i => div_nonneg (x_pos _).le hY0.le)
      (by rw [← sum_div,hYs,div_self hY0.ne']) ((1+ε)*(Λ/m)) (by positivity)
      (h.charge hε hm hn hΛ hT0 hY hY0) (by rw [h4]; positivity)
    refine ⟨l,hl,fun a Q hQ u hu c => (h1 a Q hQ u hu c).trans ?_⟩
    have h5 : 0 ≤ ∑ c, l c*welfare u c := sum_nonneg fun c _ => mul_nonneg (hl.1 c)
      (div_nonneg (sum_nonneg fun v _ => (hu v).1 c) (Nat.cast_nonneg _))
    refine mul_le_mul_of_nonneg_right ?_ h5
    rw [h4]
    have h8 : 0 ≤ ε/(2*V 0) := by positivity
    exact h.total hε hε1 hm hΛ (by linarith) hY1 hY0

#print axioms JointRanks.Predict.family_sized
end JointRanks.Predict
