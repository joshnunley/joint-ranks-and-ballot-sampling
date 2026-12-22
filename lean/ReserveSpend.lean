import ReserveTotal

/-! The rule for given charges. The payments are scaled to a fixed total, and the total of the
payments is close to its mean. -/
noncomputable section
namespace JointRanks.Field.Rates
open Finset Real Curve
variable {Ω A : Type} [Fintype Ω] [Fintype A] {F : Field Ω A} {Q : F.Rates} {x : A → ℝ}

/-- Payment from one sequence of draws. -/
def paid (Q : F.Rates) (x : A → ℝ) (s : ℕ → Ω) (c : A) : ℝ := Q.grant x s (fun i => s (Q.N+i)) c
/-- Total payment. -/
def mass (Q : F.Rates) (x : A → ℝ) (s : ℕ → Ω) : ℝ := ∑ c, Q.paid x s c
/-- Lottery made from the payments. -/
def share (Q : F.Rates) (l : ℝ) (x : A → ℝ) (s : ℕ → Ω) (c : A) : ℝ :=
  Q.paid x s c/max (Q.mass x s) l+(1-Q.mass x s/max (Q.mass x s) l)/Fintype.card A

theorem grant_congr {s s' r r' : ℕ → Ω} {c : A}
    (h1 : ∀ i < Q.N, F.seen (s i) c = F.seen (s' i) c ∧ F.gain x c (s i) = F.gain x c (s' i))
    (h2 : ∀ i < Q.N, F.skew x c (r i) = F.skew x c (r' i)) : Q.grant x s r c = Q.grant x s' r' c := by
  have e1 : F.score Q.N s c = F.score Q.N s' c := by
    unfold score
    rw [sum_congr rfl fun i hi => (h1 i (mem_range.mp hi)).1]
  have e2 : F.reading Q.N x s c = F.reading Q.N x s' c := by
    unfold reading
    rw [sum_congr rfl fun i hi => (h1 i (mem_range.mp hi)).2]
  have e3 (y : ℝ) : stake y (F.skew x c) Q.N r = stake y (F.skew x c) Q.N r' := by
    unfold stake tilt
    rw [prod_congr rfl fun i hi => by rw [h2 i (mem_range.mp hi)]]
  unfold grant size
  rw [e1,e2,e3]

/-- Bound for the payments without the part from the sizes. -/
def room (Q : F.Rates) : ℝ := 2+Q.t/(2*Q.β)
/-- Change of the total payment when one draw changes. -/
def jump (Q : F.Rates) : ℝ := 2*Q.χ*F.U₁/(Q.β*Q.N)+2*Q.room*F.U₂
/-- Bound for one payment. -/
def most (Q : F.Rates) : ℝ := Q.χ*F.Γ/Q.β+(1/F.ς+1)+Q.room

theorem room_pos : 0 < Q.room := by
  have := Q.hβ; have := Q.ht; unfold room; positivity

variable [Nonempty Ω]

omit [Nonempty Ω] in
theorem grant_parts (hx : ∀ i, 0 ≤ x i) (s r : ℕ → Ω) (c : A) : ∃ y, 0 ≤ y ∧
    Q.grant x s r c = Q.χ/Q.β*F.score Q.N s c+(if 1 ≤ x c then x c else y) ∧ y ≤ Q.room := by
  have hβ := Q.hβ
  have hκ := Q.hκ
  have hκ1 := Q.hκ1
  have ht := Q.ht
  have hh := Q.hh
  have hδ := Q.hδ
  have hδ1 := Q.hδ1
  have hxc := hx c
  have hr : 0 ≤ Q.t/(2*Q.β) := by positivity
  have e : Q.χ*F.score Q.N s c/Q.β = Q.χ/Q.β*F.score Q.N s c := by ring
  unfold grant
  rw [e]
  by_cases h1 : 1 ≤ x c
  · exact ⟨0,le_rfl,by simp only [if_pos h1],room_pos.le⟩
  · refine ⟨_,?_,by simp only [if_neg h1]; rfl,?_⟩
    · split
      · rename_i h
        have h2 := bet_nonneg (Q:=Q) hx c (size_bounds h).1 r
        have := le_max_right (x c-Q.size x s c/(8*Q.β)) 0
        positivity
      · exact hxc
    · have h1 := not_le.mp h1
      unfold room
      split
      · rename_i h
        have h3 := (size_bounds h).1
        have h2 : max (x c-Q.size x s c/(8*Q.β)) 0 ≤ 1 := max_le (by
          have : 0 ≤ Q.size x s c/(8*Q.β) := div_nonneg (by linarith) (by positivity)
          linarith) zero_le_one
        have h4 : (1+Q.κ)/(4*Q.β)*min (stake (Q.size x s c) (F.skew x c) Q.N r) Q.t ≤
            2/(4*Q.β)*Q.t := by
          have h5 := bet_nonneg (Q:=Q) hx c h3 r
          have := min_le_right (stake (Q.size x s c) (F.skew x c) Q.N r) Q.t
          gcongr; linarith
        have h5 : 2/(4*Q.β)*Q.t = Q.t/(2*Q.β) := by field_simp; ring
        linarith
      · linarith

omit [Nonempty Ω] in
theorem paid_nonneg (hx : ∀ i, 0 ≤ x i) (s : ℕ → Ω) (c : A) : 0 ≤ Q.paid x s c := by
  obtain ⟨y,h0,h1,_⟩ := grant_parts (Q:=Q) hx s (fun i => s (Q.N+i)) c
  unfold paid
  rw [h1]
  have h2 := score_nonneg (F:=F) Q.N s c
  have := Q.hβ; have := Q.hχ
  have h3 : 0 ≤ if 1 ≤ x c then x c else y := by split; exacts [hx c,h0]
  positivity

omit [Nonempty Ω] in
theorem paid_le (hx : F.Good x) (s : ℕ → Ω) (c : A) : Q.paid x s c ≤ Q.most := by
  obtain ⟨y,h0,h1,h2⟩ := grant_parts (Q:=Q) hx.1 s (fun i => s (Q.N+i)) c
  have hβ := Q.hβ
  have hχ := Q.hχ
  have hN : (0:ℝ) < Q.N := Nat.cast_pos.mpr Q.hN
  have h3 : F.score Q.N s c ≤ F.Γ := by
    unfold score
    rw [div_le_iff₀ hN]
    refine (sum_le_sum fun i _ => F.seen_le (s i) c).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  have h4 : Q.χ/Q.β*F.score Q.N s c ≤ Q.χ/Q.β*F.Γ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : (if 1 ≤ x c then x c else y) ≤ (1/F.ς+1)+Q.room := by
    have := F.cap_pos
    have h6 : 0 ≤ 1/F.ς+1 := by positivity
    split
    · linarith [hx.2 c,room_pos (Q:=Q)]
    · linarith
  unfold paid most
  rw [h1]
  have e : Q.χ*F.Γ/Q.β = Q.χ/Q.β*F.Γ := by ring
  rw [e]; linarith

omit [Nonempty Ω] in
theorem share_lottery [Nonempty A] {l : ℝ} (hl : 0 < l) (hx : ∀ i, 0 ≤ x i) (s : ℕ → Ω) :
    (∀ c, 0 ≤ Q.share l x s c) ∧ ∑ c, Q.share l x s c = 1 := by
  have h0 : 0 < max (Q.mass x s) l := lt_max_of_lt_right hl
  have hA : (0:ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : 0 ≤ 1-Q.mass x s/max (Q.mass x s) l := by
    rw [sub_nonneg,div_le_one h0]; exact le_max_left _ _
  refine ⟨fun c => add_nonneg (div_nonneg (paid_nonneg hx s c) h0.le) (by positivity),?_⟩
  unfold share
  rw [sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul]
  change Q.mass x s/_+_ = _
  field_simp; ring

omit [Nonempty Ω] in
theorem paid_joined (s s' : ℕ → Ω) (c : A) : Q.paid x (joined Q.N s s') c = Q.grant x s s' c := by
  refine grant_congr (fun i hi => ?_) fun i _ => ?_
  · have e : joined Q.N s s' i = s i := if_pos hi
    rw [e]; exact ⟨rfl,rfl⟩
  · have e : joined Q.N s s' (Q.N+i) = s' i := by simp [joined]
    rw [e]

theorem paid_mean (x : A → ℝ) (c : A) :
    draws F.p (Q.N+Q.N) (fun s => Q.paid x s c) = draws F.p Q.N fun s => Q.middle x s c := by
  rw [draws_split]
  simp only [paid_joined,grant_middle]

theorem draws_sum {ι : Type} (I : Finset ι) {p : Ω → ℝ} (hs : ∑ ω, p ω = 1) (t : ℕ)
    (f : ι → (ℕ → Ω) → ℝ) : draws p t (fun s => ∑ i ∈ I, f i s) = ∑ i ∈ I, draws p t (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [draws_const hs]
  | insert a I ha ih => simp only [sum_insert ha]; rw [draws_plus,ih]

theorem mass_mean (x : A → ℝ) :
    draws F.p (Q.N+Q.N) (Q.mass x) = ∑ c, draws F.p Q.N fun s => Q.middle x s c := by
  change draws F.p (Q.N+Q.N) (fun s => ∑ c, Q.paid x s c) = _
  rw [draws_sum _ F.p_sum]
  exact sum_congr rfl fun c _ => paid_mean x c

omit [Nonempty Ω] in
/-- One draw changes few payments. -/
theorem mass_change (hx : ∀ i, 0 ≤ x i) {s s' : ℕ → Ω} {k : ℕ} (h : ∀ i, i ≠ k → s i = s' i) :
    |Q.mass x s-Q.mass x s'| ≤ Q.jump := by
  classical
  have hβ := Q.hβ
  have hχ := Q.hχ
  have hN : (0:ℝ) < Q.N := Nat.cast_pos.mpr Q.hN
  have hR := room_pos (Q:=Q)
  have h1 (c : A) : |Q.paid x s c-Q.paid x s' c| ≤
      Q.χ/(Q.β*Q.N)*(F.seen (s k) c+F.seen (s' k) c)+
        Q.room*((if F.seen (s k) c ≠ 0 then 1 else 0)+if F.seen (s' k) c ≠ 0 then 1 else 0) := by
    have p1 := F.seen_nonneg (s k) c
    have p2 := F.seen_nonneg (s' k) c
    by_cases h0 : F.seen (s k) c = 0 ∧ F.seen (s' k) c = 0
    · have h2 (ω : Ω) (hω : F.seen ω c = 0) : F.gain x c ω = 0 ∧ F.skew x c ω = 0 := by
        have h3 := gain_le (F:=F) hx c ω
        have h4 := skew_le (F:=F) hx c ω
        rw [hω,mul_zero] at h3 h4
        exact ⟨abs_nonpos_iff.mp h3,abs_nonpos_iff.mp h4⟩
      have h3 (i : ℕ) : F.seen (s i) c = F.seen (s' i) c ∧ F.gain x c (s i) = F.gain x c (s' i) ∧
          F.skew x c (s i) = F.skew x c (s' i) := by
        by_cases hi : i = k
        · obtain ⟨a1,a2⟩ := h2 _ h0.1
          obtain ⟨b1,b2⟩ := h2 _ h0.2
          rw [hi,h0.1,h0.2,a1,a2,b1,b2]; exact ⟨rfl,rfl,rfl⟩
        · rw [h i hi]; exact ⟨rfl,rfl,rfl⟩
      have e : Q.paid x s c = Q.paid x s' c :=
        grant_congr (fun i _ => ⟨(h3 i).1,(h3 i).2.1⟩) fun i _ => (h3 _).2.2
      rw [e,sub_self,abs_zero]
      positivity
    · obtain ⟨y,y0,y1,y2⟩ := grant_parts (Q:=Q) hx s (fun i => s (Q.N+i)) c
      obtain ⟨z,z0,z1,z2⟩ := grant_parts (Q:=Q) hx s' (fun i => s' (Q.N+i)) c
      have h2 : 1 ≤ (if F.seen (s k) c ≠ 0 then (1:ℝ) else 0)+if F.seen (s' k) c ≠ 0 then 1 else 0 := by
        by_cases h3 : F.seen (s k) c = 0
        · have h4 : F.seen (s' k) c ≠ 0 := fun h4 => h0 ⟨h3,h4⟩
          rw [if_neg (not_not.mpr h3),if_pos h4]; norm_num
        · rw [if_pos h3]
          have : (0:ℝ) ≤ if F.seen (s' k) c ≠ 0 then 1 else 0 := by split <;> norm_num
          linarith
      have h3 : |F.score Q.N s c-F.score Q.N s' c| ≤ (F.seen (s k) c+F.seen (s' k) c)/Q.N := by
        unfold score
        rw [← sub_div,abs_div,abs_of_pos hN,← sum_sub_distrib]
        refine div_le_div_of_nonneg_right ?_ hN.le
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ i ∈ range Q.N, if i = k then F.seen (s k) c+F.seen (s' k) c else 0 :=
              sum_le_sum fun i _ => by
                split
                · rename_i hi
                  rw [hi]
                  exact abs_le.mpr ⟨by linarith,by linarith⟩
                · rename_i hi; rw [h i hi,sub_self,abs_zero]
          _ ≤ _ := by
              rw [sum_ite_eq']; split; exacts [le_rfl,add_nonneg p1 p2]
      have h4 : |(if 1 ≤ x c then x c else y)-if 1 ≤ x c then x c else z| ≤ Q.room := by
        split
        · rw [sub_self,abs_zero]; exact hR.le
        · exact abs_le.mpr ⟨by linarith,by linarith⟩
      have e : Q.paid x s c-Q.paid x s' c = Q.χ/Q.β*(F.score Q.N s c-F.score Q.N s' c)+
          ((if 1 ≤ x c then x c else y)-if 1 ≤ x c then x c else z) := by
        unfold paid; rw [y1,z1]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ (h4.trans (le_mul_of_one_le_right hR.le h2)))
      rw [abs_mul,abs_of_pos (div_pos hχ hβ)]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      field_simp
  have e : Q.mass x s-Q.mass x s' = ∑ c, (Q.paid x s c-Q.paid x s' c) := by
    unfold mass; rw [sum_sub_distrib]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => h1 c).trans ?_)
  have h2 (ω : Ω) : ∑ c, (if F.seen ω c ≠ 0 then (1:ℝ) else 0) ≤ F.U₂ := by
    refine le_trans (le_of_eq ?_) (F.seen_card ω)
    rw [sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib]
  have h3 : Q.χ/(Q.β*Q.N)*(∑ c, F.seen (s k) c+∑ c, F.seen (s' k) c) ≤ Q.χ/(Q.β*Q.N)*(F.U₁+F.U₁) :=
    mul_le_mul_of_nonneg_left (add_le_add (F.seen_sum _) (F.seen_sum _)) (by positivity)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add (h2 (s k)) (h2 (s' k))) hR.le
  refine (add_le_add h3 h4).trans_eq ?_
  unfold jump; ring

/-- What the lottery earns when the reserve is given. -/
theorem spend {l b y r : ℝ} {w : A → ℝ} (hl : 0 < l) (hb : 0 < b) (hx : F.Good x) (hw : ∀ c, 0 ≤ w c)
    (hw1 : ∑ c, w c ≤ 1) (hr : 0 ≤ r) (hy : y ≤ (∑ c, draws F.p Q.N (fun s => Q.middle x s c)*w c)+r)
    (hy0 : 0 ≤ y) (hU : 0 < F.U₂) (hU1 : 0 ≤ F.U₁) (hb1 : b ≤ 4*Q.N*Q.jump) :
    y*(1-max ((∑ c, draws F.p Q.N fun s => Q.middle x s c)+b-l) 0/l) ≤
      l*draws F.p (Q.N+Q.N) (fun s => ∑ c, Q.share l x s c*w c)+r+
        Q.most*exp (-(b^2/(8*Q.N*Q.jump^2))) := by
  have hβ := Q.hβ
  have hχ := Q.hχ
  have hN : (0:ℝ) < Q.N := Nat.cast_pos.mpr Q.hN
  have hR := room_pos (Q:=Q)
  have hJ : 0 < Q.jump := by unfold jump; positivity
  have hA : (0:ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  set E := ∑ c, draws F.p Q.N fun s => Q.middle x s c with hE
  have hE1 : draws F.p (Q.N+Q.N) (Q.mass x) = E := mass_mean x
  have h1 := draws_tail F.p_nonneg F.p_sum (t:=Q.N+Q.N) (by have := Q.hN; omega) hJ hb.le
    (by push_cast; linarith) (Q.mass x) (fun k _ s s' h => mass_change hx.1 h)
  rw [hE1] at h1
  have e1 : -(b^2/(4*((Q.N+Q.N:ℕ):ℝ)*Q.jump^2)) = -(b^2/(8*Q.N*Q.jump^2)) := by push_cast; congr 2; ring
  rw [e1] at h1
  set q := exp (-(b^2/(8*Q.N*Q.jump^2)))
  set L := max l (E+b) with hL
  have hL0 : 0 < L := lt_max_of_lt_left hl
  have hmost : 0 ≤ Q.most := by
    have := F.cap_pos; have := F.Γ_nonneg; unfold most; positivity
  have h2 (s : ℕ → Ω) : 1/L*(∑ c, Q.paid x s c*w c) ≤ (∑ c, Q.share l x s c*w c)+
      Q.most/l*(if Q.mass x s ≤ E+b then 0 else 1) := by
    have hm : 0 < max (Q.mass x s) l := lt_max_of_lt_right hl
    have p0 : 0 ≤ ∑ c, Q.paid x s c*w c :=
      sum_nonneg fun c _ => mul_nonneg (paid_nonneg hx.1 s c) (hw c)
    have p1 : (∑ c, Q.paid x s c*w c)/max (Q.mass x s) l ≤ ∑ c, Q.share l x s c*w c := by
      rw [sum_div]
      refine sum_le_sum fun c _ => ?_
      unfold share
      rw [add_mul,div_mul_eq_mul_div]
      refine le_add_of_nonneg_right (mul_nonneg (div_nonneg ?_ hA) (hw c))
      rw [sub_nonneg,div_le_one hm]; exact le_max_left _ _
    split
    · rename_i h
      have h3 : max (Q.mass x s) l ≤ L := max_le (h.trans (le_max_right _ _)) (le_max_left _ _)
      have h4 : (∑ c, Q.paid x s c*w c)/L ≤ (∑ c, Q.paid x s c*w c)/max (Q.mass x s) l :=
        div_le_div_of_nonneg_left p0 hm h3
      have e : 1/L*(∑ c, Q.paid x s c*w c) = (∑ c, Q.paid x s c*w c)/L := by ring
      rw [e]; linarith
    · have h3 : ∑ c, Q.paid x s c*w c ≤ Q.most := by
        calc _ ≤ ∑ c, Q.most*w c := sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (paid_le hx s c) (hw c)
          _ = Q.most*∑ c, w c := by rw [mul_sum]
          _ ≤ Q.most*1 := mul_le_mul_of_nonneg_left hw1 hmost
          _ = _ := mul_one _
      have h4 : 1/L*(∑ c, Q.paid x s c*w c) ≤ 1/l*Q.most :=
        mul_le_mul (one_div_le_one_div_of_le hl (le_max_left _ _)) h3 p0 (by positivity)
      have h5 : 0 ≤ ∑ c, Q.share l x s c*w c := le_trans (by positivity) p1
      have e : 1/l*Q.most = Q.most/l*1 := by ring
      linarith
  have h3 := draws_mono F.p_nonneg (Q.N+Q.N) h2
  rw [draws_scale,draws_plus,draws_scale,draws_sum _ F.p_sum] at h3
  have h4 (c : A) : draws F.p (Q.N+Q.N) (fun s => Q.paid x s c*w c) =
      draws F.p Q.N (fun s => Q.middle x s c)*w c := by
    rw [← paid_mean,mul_comm,← draws_scale]
    exact congrArg _ (funext fun s => mul_comm _ _)
  simp only [h4] at h3
  set D := draws F.p (Q.N+Q.N) (fun s => ∑ c, Q.share l x s c*w c)
  set W := ∑ c, draws F.p Q.N (fun s => Q.middle x s c)*w c
  have h5 : l/L*W ≤ l*D+Q.most*q := by
    have h6 := mul_le_mul_of_nonneg_left (h3.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left h1 (show 0 ≤ Q.most/l by positivity)))) hl.le
    have e2 : l*(1/L*W) = l/L*W := by ring
    have e3 : l*(D+Q.most/l*q) = l*D+Q.most*q := by field_simp
    rwa [e2,e3] at h6
  have h6 : 1-max (E+b-l) 0/l ≤ l/L := by
    rw [le_div_iff₀ hL0]
    have h7 : L = l+max (E+b-l) 0 := by
      rw [hL]
      rcases le_total l (E+b) with h | h
      · rw [max_eq_right h,max_eq_left (by linarith)]; ring
      · rw [max_eq_left h,max_eq_right (by linarith)]; ring
    rw [h7]
    have : (1-max (E+b-l) 0/l)*(l+max (E+b-l) 0) = l-max (E+b-l) 0^2/l := by field_simp; ring
    rw [this]
    have : 0 ≤ max (E+b-l) 0^2/l := by positivity
    linarith
  have h7 : l/L ≤ 1 := (div_le_one hL0).mpr (le_max_left _ _)
  have h8 : 0 ≤ l/L := by positivity
  calc _ ≤ y*(l/L) := mul_le_mul_of_nonneg_left h6 hy0
    _ ≤ (W+r)*(l/L) := mul_le_mul_of_nonneg_right hy h8
    _ = l/L*W+r*(l/L) := by ring
    _ ≤ (l*D+Q.most*q)+r := add_le_add h5 (mul_le_of_le_one_right hr h7)
    _ = _ := by ring

#print axioms JointRanks.Field.Rates.mass_change
#print axioms JointRanks.Field.Rates.spend
end JointRanks.Field.Rates
