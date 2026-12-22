import ReservePay

/-! The total of the mean payments, and the part of a name's utility that the payments leave out. -/
noncomputable section
namespace JointRanks.Field.Rates
open Finset Real Curve
variable {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty Ω] {F : Field Ω A} {Q : F.Rates} {x : A → ℝ}

theorem middle_high (hx : ∀ i, 0 ≤ x i) {c : A} (hx1 : x c < 1) (s : ℕ → Ω) :
    Q.middle x s c ≤ Q.χ/Q.β*F.score Q.N s c+(x c+(F.C x c-F.M x c/2+Q.κ*F.C x c)/(4*Q.β))+
      if Q.h ≤ F.reading Q.N x s c then Q.δ+max (F.M x c/(8*Q.β)-x c) 0+
        3/Q.β*|F.reading Q.N x s c-F.M x c| else 0 := by
  have hβ := Q.hβ
  have hκ := Q.hκ
  have hκ1 := Q.hκ1
  have hC := F.C_nonneg x hx c
  have hB0 := F.B_nonneg x hx c
  have hB := F.B_le x hx c
  have hM0 := F.M_nonneg hx c
  have hCM := F.M_half hx c
  have e1 : Q.χ*F.score Q.N s c/Q.β = Q.χ/Q.β*F.score Q.N s c := by ring
  have hc0 : 0 ≤ (F.C x c-F.M x c/2+Q.κ*F.C x c)/(4*Q.β) :=
    div_nonneg (by nlinarith [mul_nonneg hκ.le hC]) (by positivity)
  by_cases h : Q.h ≤ F.reading Q.N x s c
  · rw [if_pos h]
    unfold middle
    rw [if_neg (not_le.mpr hx1),if_pos h,e1]
    obtain ⟨h1,_⟩ := size_bounds h
    have hh := Q.hh
    have h2 := bet_upper (Q:=Q) hx c h1
    set r := Q.size x s c
    set D := draws F.p Q.N (fun s' => min (stake r (F.skew x c) Q.N s') Q.t)
    have h3 := amount_upper (r:=r) (M:=F.M x c) (s:=2*F.M x c-F.B x c) (by linarith) hM0
      (by linarith) (by linarith) hC (F.double x hx c)
    have h4 := size_over (Q:=Q) (x:=x) (s:=s) (c:=c)
    have h5 : max (F.reading Q.N x s c-F.M x c) 0 ≤ |F.reading Q.N x s c-F.M x c| :=
      max_le (le_abs_self _) (abs_nonneg _)
    set P := max (r-F.M x c) 0
    have hP0 : 0 ≤ P := le_max_right _ _
    have hP1 : r-F.M x c ≤ P := le_max_left _ _
    have hPe : P ≤ |F.reading Q.N x s c-F.M x c| := h4.trans h5
    have h6 : (1+Q.κ)*D-r/2 ≤ F.C x c-F.M x c/2+Q.κ*F.C x c+8*P := by
      have h7 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1+Q.κ by linarith)
      have h8 : amount r (2*F.M x c-F.B x c) ≤ F.C x c+6*P := by linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hκ.le
      nlinarith [mul_le_mul_of_nonneg_right hκ1 hP0]
    have h7 : ((1+Q.κ)*D-r/2)/(4*Q.β) ≤ (F.C x c-F.M x c/2+Q.κ*F.C x c+8*P)/(4*Q.β) := by gcongr
    have h8 : max (x c-r/(8*Q.β)) 0 ≤ x c-r/(8*Q.β)+max (F.M x c/(8*Q.β)-x c) 0+P/(8*Q.β) := by
      have h9 := le_max_left (F.M x c/(8*Q.β)-x c) 0
      have h10 := le_max_right (F.M x c/(8*Q.β)-x c) 0
      have h11 : r/(8*Q.β) ≤ F.M x c/(8*Q.β)+P/(8*Q.β) := by rw [← add_div]; gcongr; linarith
      have h12 : 0 ≤ P/(8*Q.β) := by positivity
      exact max_le (by linarith) (by linarith)
    have e2 : ((1+Q.κ)*D-r/2)/(4*Q.β) = (1+Q.κ)/(4*Q.β)*D-r/(8*Q.β) := by field_simp; ring
    have e3 : (F.C x c-F.M x c/2+Q.κ*F.C x c+8*P)/(4*Q.β) =
        (F.C x c-F.M x c/2+Q.κ*F.C x c)/(4*Q.β)+2/Q.β*P := by field_simp; ring
    have e4 : P/(8*Q.β)+2/Q.β*P ≤ 3/Q.β*P := by
      have : P/(8*Q.β) ≤ 1/Q.β*P := by
        rw [div_le_iff₀ (by positivity)]; field_simp; linarith
      have e5 : 3/Q.β*P = 1/Q.β*P+2/Q.β*P := by ring
      linarith
    have h9 : 3/Q.β*P ≤ 3/Q.β*|F.reading Q.N x s c-F.M x c| := by gcongr
    linarith
  · rw [if_neg h,middle_else hx1 h,e1]; linarith

/-- Mean payment of a name. -/
theorem pay_high (hx : ∀ i, 0 ≤ x i) (c : A) :
    draws F.p Q.N (fun s => Q.middle x s c) ≤ x c+(F.C x c-F.M x c/2+Q.κ*F.C x c)/(4*Q.β)+
      7*Q.χ/Q.β*F.g c+if Q.h ≤ 2*F.top c ∧ x c < 1 then Q.δ+max (F.M x c/(8*Q.β)-x c) 0 else 0 := by
  have hβ := Q.hβ
  have hχ := Q.hχ
  have hh := Q.hh
  have hδ := Q.hδ
  have hκ := Q.hκ
  have hg0 := F.g_nonneg c
  have hC := F.C_nonneg x hx c
  have hCM := F.M_half hx c
  have hc0 : 0 ≤ (F.C x c-F.M x c/2+Q.κ*F.C x c)/(4*Q.β) :=
    div_nonneg (by nlinarith [mul_nonneg hκ.le hC]) (by positivity)
  have hn : 0 ≤ Q.χ/Q.β*F.g c := by positivity
  have e7 : 7*Q.χ/Q.β*F.g c = Q.χ/Q.β*F.g c+6*(Q.χ/Q.β*F.g c) := by ring
  by_cases hx1 : 1 ≤ x c
  · have e : (fun s => Q.middle x s c) = fun s => x c+Q.χ/Q.β*F.score Q.N s c := by
      funext s; unfold middle; rw [if_pos hx1]; ring
    rw [e,draws_add F.p_sum,draws_scale,score_mean Q.hN,if_neg fun h => absurd h.2 (not_lt.mpr hx1),e7]
    linarith
  have hx1 := not_le.mp hx1
  set K₀ := Q.δ+max (F.M x c/(8*Q.β)-x c) 0
  have hK0 : 0 ≤ K₀ := add_nonneg hδ.le (le_max_right _ _)
  let e (s : ℕ → Ω) := |F.reading Q.N x s c-F.M x c|
  have h1 := draws_mono F.p_nonneg Q.N fun s => middle_high (Q:=Q) hx hx1 s
  rw [draws_plus,show (fun s => Q.χ/Q.β*F.score Q.N s c+(x c+(F.C x c-F.M x c/2+Q.κ*F.C x c)/(4*Q.β))) =
    fun s => (x c+(F.C x c-F.M x c/2+Q.κ*F.C x c)/(4*Q.β))+Q.χ/Q.β*F.score Q.N s c from
      funext fun s => by ring,draws_add F.p_sum,draws_scale,score_mean Q.hN] at h1
  suffices h2 : draws F.p Q.N (fun s => if Q.h ≤ F.reading Q.N x s c then K₀+
      3/Q.β*|F.reading Q.N x s c-F.M x c| else 0) ≤ 6*(Q.χ/Q.β*F.g c)+
        if Q.h ≤ 2*F.top c ∧ x c < 1 then K₀ else 0 by rw [e7]; linarith
  by_cases ht : Q.h ≤ 2*F.top c
  · rw [if_pos ⟨ht,hx1⟩]
    have h2 : draws F.p Q.N (fun s => if Q.h ≤ F.reading Q.N x s c then K₀+
        3/Q.β*|F.reading Q.N x s c-F.M x c| else 0) ≤ draws F.p Q.N fun s => K₀+3/Q.β*e s :=
      draws_mono F.p_nonneg _ fun s => by
        split
        · exact le_rfl
        · have := abs_nonneg (F.reading Q.N x s c-F.M x c); positivity
    rw [draws_add F.p_sum,draws_scale] at h2
    have h3 : draws F.p Q.N e ≤ 2*Q.χ*F.g c := by
      refine reading_abs hx c (by positivity) ?_
      have h5 := ht.trans (mul_le_mul_of_nonneg_left (F.top_le c) two_pos.le)
      have hc : 0 < F.c₂ := by
        rcases F.c₂_nonneg.eq_or_lt with h8 | h8
        · rw [← h8] at h5; linarith
        · exact h8
      have h6 : Q.noise*F.c₂ ≤ Q.χ^2*(2*(F.c₂*F.g c)) :=
        Q.noise₁.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg _))
      have h8 : Q.noise ≤ 2*Q.χ^2*F.g c := le_of_mul_le_mul_right (by linarith) hc
      nlinarith [mul_le_mul_of_nonneg_right h8 hg0,mul_nonneg (sq_nonneg Q.χ) (sq_nonneg (F.g c))]
    have h4 : 3/Q.β*draws F.p Q.N e ≤ 3/Q.β*(2*Q.χ*F.g c) := by gcongr
    have e5 : 3/Q.β*(2*Q.χ*F.g c) = 6*(Q.χ/Q.β*F.g c) := by ring
    linarith
  · rw [if_neg fun h => ht h.1,add_zero]
    have ht := not_le.mp ht
    have hMt := F.M_top x hx c
    have hM0 := F.M_nonneg hx c
    have hK1 : K₀ ≤ Q.δ+Q.h/(16*Q.β) := by
      have h3 : F.M x c/(8*Q.β) ≤ Q.h/(16*Q.β) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have : max (F.M x c/(8*Q.β)-x c) 0 ≤ Q.h/(16*Q.β) :=
        max_le (by linarith [hx c]) (by positivity)
      simp only [K₀]; linarith
    have h2 (s : ℕ → Ω) : (if Q.h ≤ F.reading Q.N x s c then K₀+
        3/Q.β*|F.reading Q.N x s c-F.M x c| else 0) ≤
          (4*Q.δ/Q.h^2+7/(Q.β*Q.h))*(F.reading Q.N x s c-F.M x c)^2 := by
      split
      · rename_i h
        rw [← sq_abs (F.reading Q.N x s c-F.M x c)]
        have h3 : Q.h/2 ≤ |F.reading Q.N x s c-F.M x c| := le_trans (by linarith) (le_abs_self _)
        set y := |F.reading Q.N x s c-F.M x c|
        have hy : 0 < y := by linarith
        have h4 : 1 ≤ 4*y^2/Q.h^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
        have h5 : y ≤ 2*y^2/Q.h := by rw [le_div_iff₀ hh]; nlinarith
        have h6 : K₀*1 ≤ (Q.δ+Q.h/(16*Q.β))*(4*y^2/Q.h^2) :=
          mul_le_mul hK1 h4 zero_le_one (by positivity)
        have h7 : 3/Q.β*y ≤ 3/Q.β*(2*y^2/Q.h) := by gcongr
        have e1 : (Q.δ+Q.h/(16*Q.β))*(4*y^2/Q.h^2)+3/Q.β*(2*y^2/Q.h) =
            (4*Q.δ/Q.h^2+(1/4+6)/(Q.β*Q.h))*y^2 := by field_simp; ring
        have e2 : (4*Q.δ/Q.h^2+(1/4+6)/(Q.β*Q.h))*y^2 ≤ (4*Q.δ/Q.h^2+7/(Q.β*Q.h))*y^2 := by
          gcongr; norm_num
        linarith
      · positivity
    have h3 := draws_mono F.p_nonneg Q.N h2
    rw [draws_scale] at h3
    have h4 := mul_le_mul_of_nonneg_left (reading_square (Q:=Q) hx c)
      (show 0 ≤ 4*Q.δ/Q.h^2+7/(Q.β*Q.h) by positivity)
    have h5 := mul_le_mul_of_nonneg_right Q.noise₄ (show 0 ≤ F.g c/Q.β by positivity)
    have e1 : (4*Q.δ/Q.h^2+7/(Q.β*Q.h))*(Q.noise*F.g c) =
        F.k₁^2*F.Γ/Q.N*(4*Q.δ*Q.β/Q.h^2+7/Q.h)*(F.g c/Q.β) := by
      unfold noise; field_simp
    have e2 : Q.χ*(F.g c/Q.β) = Q.χ/Q.β*F.g c := by ring
    linarith

omit [Nonempty Ω] in
/-- The deep charge in terms of the load. -/
theorem deep_load (hx : ∀ i, 0 ≤ x i) {c : A} (hx1 : x c < 1) :
    2*F.a x c+F.M x c/(8*(x c+Q.δ)) ≤ Q.β+(2*max (F.load Q.δ x c-Q.β) 0+F.ς*Q.β+
      F.ς*F.top c/(4*Q.δ)) := by
  have hδ := Q.hδ
  have hς := F.cap_pos
  have hς1 := F.cap_one
  have hxc := hx c
  have ha := F.a_nonneg hx c
  have h1 := F.part_ge x hx c hx1.le
  have ht : 0 ≤ F.top c := (F.M_nonneg hx c).trans (F.M_top x hx c)
  have h2 : F.M x c/(8*(x c+Q.δ)) ≤
      (1+F.ς)*(F.part x c/(8*(x c+Q.δ)))+F.ς*F.top c/(4*Q.δ) := by
    have h3 : F.M x c/(8*(x c+Q.δ)) ≤ ((1+F.ς)*F.part x c+2*F.ς*F.top c)/(8*(x c+Q.δ)) := by gcongr
    have h4 : 2*F.ς*F.top c/(8*(x c+Q.δ)) ≤ F.ς*F.top c/(4*Q.δ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hς.le ht) hxc]
    rw [add_div] at h3
    have e : (1+F.ς)*F.part x c/(8*(x c+Q.δ)) = (1+F.ς)*(F.part x c/(8*(x c+Q.δ))) := by ring
    linarith
  have h3 : F.load Q.δ x c = 2*F.a x c+F.part x c/(8*(x c+Q.δ)) := rfl
  have h4 := le_max_left (F.load Q.δ x c-Q.β) 0
  have h5 := le_max_right (F.load Q.δ x c-Q.β) 0
  have h6 : F.load Q.δ x c ≤ Q.β+max (F.load Q.δ x c-Q.β) 0 := by linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 1+F.ς by linarith)
  have h8 := mul_le_mul_of_nonneg_right hς1 h5
  have h9 := mul_nonneg hς.le ha
  have h10 : (1+F.ς)*F.load Q.δ x c = (1+F.ς)*(2*F.a x c+F.part x c/(8*(x c+Q.δ))) := by rw [h3]
  linarith

omit [Nonempty Ω] in
theorem reserve_excess (hx : ∀ i, 0 ≤ x i) {c : A} (hx1 : x c < 1) :
    max (F.M x c/(8*Q.β)-x c) 0 ≤ Q.δ+2/Q.β*(2*max (F.load Q.δ x c-Q.β) 0+F.ς*Q.β+
      F.ς*F.top c/(4*Q.δ)) := by
  have hδ := Q.hδ
  have hβ := Q.hβ
  have hς := F.cap_pos
  have hxc := hx c
  have ht : 0 ≤ F.top c := (F.M_nonneg hx c).trans (F.M_top x hx c)
  have h5 := le_max_right (F.load Q.δ x c-Q.β) 0
  have h1 := deep_load (Q:=Q) hx hx1
  set Z := 2*max (F.load Q.δ x c-Q.β) 0+F.ς*Q.β+F.ς*F.top c/(4*Q.δ)
  have hZ : 0 ≤ Z := by positivity
  have h2 : F.M x c/(8*(x c+Q.δ)) ≤ Q.β+Z := by linarith [F.a_nonneg hx c]
  rw [div_le_iff₀ (by positivity)] at h2
  refine max_le ?_ (by positivity)
  have h3 : F.M x c/(8*Q.β) ≤ (Q.β+Z)*(8*(x c+Q.δ))/(8*Q.β) := by gcongr
  have h4 : (Q.β+Z)*(8*(x c+Q.δ))/(8*Q.β) = x c+Q.δ+(x c+Q.δ)*(1/Q.β*Z) := by field_simp
  have h6 : (x c+Q.δ)*(1/Q.β*Z) ≤ 2*(1/Q.β*Z) :=
    mul_le_mul_of_nonneg_right (by linarith [Q.hδ1]) (by positivity)
  have e : 2/Q.β*Z = 2*(1/Q.β*Z) := by ring
  linarith

/-- Loads above the target, for names that may get a payment. -/
def spill (Q : F.Rates) (x : A → ℝ) : ℝ :=
  ∑ c, if Q.h ≤ 2*F.top c then max (F.load Q.δ x c-Q.β) 0 else 0
/-- Fixed losses in the total. -/
def waste (Q : F.Rates) : ℝ := (Q.κ*F.L₁/4+7*Q.χ*F.G₁)/Q.β+
  (4*Q.δ/Q.h+4*F.ς/Q.h+F.ς/(2*Q.δ*Q.β))*(2*F.L₁)

/-- The total of the mean payments. -/
theorem pay_total (hx : ∀ i, 0 ≤ x i) :
    ∑ c, draws F.p Q.N (fun s => Q.middle x s c) ≤ F.budget Q.β x/Q.β+Q.waste+4/Q.β*Q.spill x := by
  have hβ := Q.hβ
  have hχ := Q.hχ
  have hh := Q.hh
  have hδ := Q.hδ
  have hκ := Q.hκ
  have hς := F.cap_pos
  have h1 (c : A) : draws F.p Q.N (fun s => Q.middle x s c) ≤
      (x c+(F.C x c-F.M x c/2)/(4*Q.β))+Q.κ/(4*Q.β)*F.C x c+7*Q.χ/Q.β*F.g c+
        (4*Q.δ/Q.h+4*F.ς/Q.h+F.ς/(2*Q.δ*Q.β))*F.top c+
          4/Q.β*(if Q.h ≤ 2*F.top c then max (F.load Q.δ x c-Q.β) 0 else 0) := by
    have h2 := pay_high (Q:=Q) hx c
    have ht : 0 ≤ F.top c := (F.M_nonneg hx c).trans (F.M_top x hx c)
    have h5 := le_max_right (F.load Q.δ x c-Q.β) 0
    have e1 : (F.C x c-F.M x c/2+Q.κ*F.C x c)/(4*Q.β) =
        (F.C x c-F.M x c/2)/(4*Q.β)+Q.κ/(4*Q.β)*F.C x c := by ring
    rw [e1] at h2
    have h6 : (if Q.h ≤ 2*F.top c ∧ x c < 1 then Q.δ+max (F.M x c/(8*Q.β)-x c) 0 else 0) ≤
        (4*Q.δ/Q.h+4*F.ς/Q.h+F.ς/(2*Q.δ*Q.β))*F.top c+
          4/Q.β*(if Q.h ≤ 2*F.top c then max (F.load Q.δ x c-Q.β) 0 else 0) := by
      split
      · rename_i h
        rw [if_pos h.1]
        have h7 := reserve_excess (Q:=Q) hx h.2
        have h8 : 1 ≤ 2*F.top c/Q.h := by rw [le_div_iff₀ hh]; linarith [h.1]
        have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ 2*Q.δ+2*F.ς by positivity)
        have e2 : 2/Q.β*(2*max (F.load Q.δ x c-Q.β) 0+F.ς*Q.β+F.ς*F.top c/(4*Q.δ)) =
            4/Q.β*max (F.load Q.δ x c-Q.β) 0+2*F.ς+F.ς/(2*Q.δ*Q.β)*F.top c := by field_simp; ring
        have e3 : (2*Q.δ+2*F.ς)*(2*F.top c/Q.h) = (4*Q.δ/Q.h+4*F.ς/Q.h)*F.top c := by ring
        rw [e2] at h7
        rw [e3] at h9
        linarith
      · have : 0 ≤ if Q.h ≤ 2*F.top c then max (F.load Q.δ x c-Q.β) 0 else 0 := by
          split; exacts [h5,le_rfl]
        positivity
    linarith
  refine (sum_le_sum fun c _ => h1 c).trans ?_
  simp only [sum_add_distrib,← mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (F.C_sum x hx) (show 0 ≤ Q.κ/(4*Q.β) by positivity)
  have h3 := mul_le_mul_of_nonneg_left F.g_sum (show 0 ≤ 7*Q.χ/Q.β by positivity)
  have h4 := mul_le_mul_of_nonneg_left F.top_sum
    (show 0 ≤ 4*Q.δ/Q.h+4*F.ς/Q.h+F.ς/(2*Q.δ*Q.β) by positivity)
  have e1 : ∑ c, x c+∑ c, (F.C x c-F.M x c/2)/(4*Q.β) = F.budget Q.β x/Q.β := by
    unfold budget
    rw [← sum_div,add_div]
    generalize ∑ c, (F.C x c-F.M x c/2) = y
    generalize ∑ c, x c = w
    field_simp
  have e2 : Q.waste = Q.κ/(4*Q.β)*F.L₁+7*Q.χ/Q.β*F.G₁+
      (4*Q.δ/Q.h+4*F.ς/Q.h+F.ς/(2*Q.δ*Q.β))*(2*F.L₁) := by unfold waste; field_simp
  rw [e1,e2]
  unfold spill
  linarith

/-- Loads above the target, for names with a small mean size. -/
def miss (Q : F.Rates) (x : A → ℝ) (c : A) : ℝ :=
  if F.g c ≤ Q.β/Q.χ then max (F.load Q.δ x c-Q.β) 0 else 0

omit [Fintype Ω] [Fintype A] [Nonempty Ω] in
theorem short_scale {κ b B m z a : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1/2) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hz : 0 < z) (hm : (1-κ)*z ≤ m) (h : a+B/(4*z) ≤ b) : 0 < m ∧ a+B/(4*m) ≤ (1+2*κ)*b := by
  have hm0 : 0 < m := lt_of_lt_of_le (mul_pos (by linarith) hz) hm
  have h9 : B/(4*m) ≤ (1+2*κ)*(B/(4*z)) := by
    rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by positivity)]
    have h10 : z ≤ (1+2*κ)*m := by
      have := mul_le_mul_of_nonneg_left hm (show 0 ≤ 1+2*κ by linarith)
      nlinarith [mul_nonneg (mul_nonneg hκ (show 0 ≤ 1-2*κ by linarith)) hz.le]
    have := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 4*B by linarith)
    linarith
  have h14 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+2*κ by linarith)
  exact ⟨hm0,by nlinarith [mul_nonneg hκ ha]⟩

omit [Fintype Ω] [Fintype A] [Nonempty Ω] in
theorem short_sum {κ b y w : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1/2) (hb : 0 ≤ b) (hy : 0 ≤ y)
    (h : w ≤ (1+κ)*b+2*y) : (1+2*κ)*w ≤ (1+5*κ)*b+4*y := by
  have h14 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+2*κ by linarith)
  nlinarith [mul_nonneg hy (show 0 ≤ 1-2*κ by linarith),
    mul_nonneg (mul_nonneg hκ hb) (show 0 ≤ 1-κ by linarith)]

/-- The mean payment covers a name with a large deep charge. -/
theorem large_short (hx : ∀ i, 0 ≤ x i) {c : A} (hς : F.ς*(1+Q.cap/(4*Q.δ*Q.β)) ≤ Q.κ)
    (hg : F.g c ≤ Q.β/Q.χ) (hx1 : x c < 1) (hM : 2*Q.h ≤ F.M x c) :
    0 < draws F.p Q.N (fun s => Q.middle x s c) ∧
      F.a x c+F.B x c/(4*draws F.p Q.N fun s => Q.middle x s c) ≤ (1+5*Q.κ)*Q.β+4*Q.miss x c := by
  have hβ := Q.hβ
  have hχ := Q.hχ
  have hδ := Q.hδ
  have hκ := Q.hκ
  have hκ1 := Q.hκ1
  have hς0 := F.cap_pos
  have hm : Q.miss x c = max (F.load Q.δ x c-Q.β) 0 := if_pos hg
  have h0 : 0 ≤ Q.miss x c := by rw [hm]; exact le_max_right _ _
  have hB0 := F.B_nonneg x hx c
  have hB := F.B_le x hx c
  have hM0 := F.M_nonneg hx c
  have h6 := pay_large hx hg hx1 hM
  have h7 := deep_load (Q:=Q) hx hx1
  rw [← hm] at h7
  have ht0 : 0 ≤ F.top c := hM0.trans (F.M_top x hx c)
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = 2*Q.miss x c+F.ς*Q.β+F.ς*F.top c/(4*Q.δ) := ⟨_,rfl⟩
  rw [← hZ] at h7
  have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
  have hxc := hx c
  obtain ⟨z,hz,hz1,hz2⟩ := payment (a:=F.a x c) (P:=x c+Q.δ) (β:=Q.β+Z) (M:=F.M x c) (B:=F.B x c)
    (F.a_nonneg hx c) (by positivity) hB0 hB (by positivity) h7
  have hz0 : 0 < z := lt_of_lt_of_le (by positivity) hz1
  have hn : 0 ≤ amount (F.M x c) (2*F.M x c-F.B x c)-F.M x c/2 := by
    have h8 := amount_half (s:=2*F.M x c-F.B x c) (M:=F.M x c) hM0 (by linarith)
    rw [sub_self,max_self,mul_zero,sub_zero] at h8
    linarith
  have h8 : (1-Q.κ)*z ≤ draws F.p Q.N (fun s => Q.middle x s c) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h6
    rw [hz]
    have : (amount (F.M x c) (2*F.M x c-F.B x c)-F.M x c/2)/(4*(Q.β+Z)) ≤
        (amount (F.M x c) (2*F.M x c-F.B x c)-F.M x c/2)/(4*Q.β) :=
      div_le_div_of_nonneg_left hn (by positivity) (by linarith)
    linarith
  obtain ⟨h9,h10⟩ := short_scale hκ.le hκ1 (F.a_nonneg hx c) hB0 hz0 h8 hz2
  refine ⟨h9,h10.trans (short_sum hκ.le hκ1 hβ.le h0 ?_)⟩
  have h12 : F.top c ≤ Q.cap := by
    have h13 := mul_le_mul_of_nonneg_left hg F.c₂_nonneg
    have h14 : F.c₂*(Q.β/Q.χ) ≤ Q.cap := by
      rw [mul_div_assoc',div_le_iff₀ hχ]; linarith [Q.cap_charge]
    linarith [F.top_le c]
  have h13 : F.ς*F.top c/(4*Q.δ) ≤ F.ς*Q.cap/(4*Q.δ) := by gcongr
  have h14 := mul_le_mul_of_nonneg_right hς hβ.le
  have e : F.ς*(1+Q.cap/(4*Q.δ*Q.β))*Q.β = F.ς*Q.β+F.ς*Q.cap/(4*Q.δ) := by field_simp
  rw [hZ]
  linarith

/-- What the payments leave out for one name. -/
theorem pay_short (hx : ∀ i, 0 ≤ x i) {c : A} {y u : ℝ} (hς : F.ς*(1+Q.cap/(4*Q.δ*Q.β)) ≤ Q.κ)
    (h1 : y ≤ u+F.a x c+2*F.top c)
    (h2 : 0 < draws F.p Q.N (fun s => Q.middle x s c) →
      y ≤ u+F.a x c+F.B x c/(4*draws F.p Q.N fun s => Q.middle x s c))
    (h3 : 1 ≤ draws F.p Q.N (fun s => Q.middle x s c) → y ≤ u) :
    y ≤ u+(1+5*Q.κ)*Q.β+4*Q.miss x c := by
  have hβ := Q.hβ
  have hχ := Q.hχ
  have hh := Q.hh
  have hδ := Q.hδ
  have hκ := Q.hκ
  have hκ1 := Q.hκ1
  have hς0 := F.cap_pos
  have h0 : 0 ≤ Q.miss x c := by unfold miss; split; exacts [le_max_right _ _,le_rfl]
  have hκβ := mul_pos hκ hβ
  by_cases hf : Q.β/Q.χ < F.g c ∨ 1 ≤ x c
  · have := h3 (pay_full hx hf); linarith
  rw [not_or,not_lt,not_le] at hf
  obtain ⟨hg,hx1⟩ := hf
  have hm : Q.miss x c = max (F.load Q.δ x c-Q.β) 0 := if_pos hg
  have h5 := le_max_left (F.load Q.δ x c-Q.β) 0
  have hB0 := F.B_nonneg x hx c
  have hB := F.B_le x hx c
  have hM0 := F.M_nonneg hx c
  have ha := F.a_nonneg hx c
  have hMt := F.M_top x hx c
  have hload : 2*F.a x c ≤ F.load Q.δ x c := by
    have := hx c
    exact le_add_of_nonneg_right (div_nonneg (F.part_nonneg x hx c) (by positivity))
  have ha2 : F.a x c ≤ (Q.β+Q.miss x c)/2 := by rw [hm]; linarith
  have hr := pay_reserve hx hg hx1
  set m := draws F.p Q.N (fun s => Q.middle x s c)
  by_cases ht : F.top c ≤ Q.κ*Q.β
  · linarith
  have ht := not_le.mp ht
  have ht0 : 0 < F.top c := by linarith
  have hg0 := F.g_nonneg c
  have hc : 0 < F.c₂ := by
    rcases F.c₂_nonneg.eq_or_lt with h8 | h8
    · have := F.top_le c; rw [← h8,zero_mul] at this; linarith
    · exact h8
  by_cases hM : F.M x c ≤ 2*Q.h
  · have h6 : Q.χ*F.top c/(2*F.c₂*Q.β) ≤ m := by
      refine le_trans ?_ (le_trans (le_add_of_nonneg_left (hx c)) hr)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := mul_le_mul_of_nonneg_left (F.top_le c) (show 0 ≤ Q.χ*(2*Q.β) by positivity)
      linarith
    have hm0 : 0 < m := lt_of_lt_of_le (by positivity) h6
    have h7 : F.B x c/(4*m) ≤ Q.κ*Q.β := by
      rw [div_le_iff₀ (by positivity)]
      have h8 : Q.χ*(Q.κ*Q.β)/(2*F.c₂*Q.β) ≤ m := le_trans (by gcongr) h6
      have h9 : Q.χ*(Q.κ*Q.β)/(2*F.c₂*Q.β) = Q.χ*Q.κ/(2*F.c₂) := by field_simp
      rw [h9,div_le_iff₀ (by positivity)] at h8
      have h10 := Q.tiny
      have h11 := mul_le_mul_of_nonneg_left h8 hκβ.le
      have h12 : F.c₂*(4*Q.h) ≤ F.c₂*(Q.κ*Q.β*(4*m)) := by linarith
      have := le_of_mul_le_mul_left h12 hc
      linarith
    have := h2 hm0
    linarith
  · obtain ⟨h6,h7⟩ := large_short hx hς hg hx1 (not_le.mp hM).le
    have := h2 h6
    linarith

#print axioms JointRanks.Field.Rates.pay_total
#print axioms JointRanks.Field.Rates.pay_short
end JointRanks.Field.Rates
