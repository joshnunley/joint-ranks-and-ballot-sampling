import Reserve
import Stake

/-! Payments. Two groups of further draws turn a reserve into payments: the first gives the
estimated size of each deep charge, and the second gives the product estimates. -/
noncomputable section
namespace JointRanks
open Finset Real Curve
variable {Ω A : Type} [Fintype Ω] [Fintype A] [Nonempty Ω]

theorem draws_square {p : Ω → ℝ} (hs : ∑ ω, p ω = 1) (g : Ω → ℝ) (h0 : ∑ ω, p ω*g ω = 0) (N : ℕ) :
    draws p N (fun s => (∑ i ∈ range N, g (s i))^2) = N*∑ ω, p ω*g ω^2 := by
  induction N with
  | zero => simp [draws]
  | succ N ih =>
    rw [draws]
    have h (ω : Ω) : draws p N (fun ds => (∑ i ∈ range (N+1), g (Nat.casesOn i ω ds))^2) =
        g ω^2+N*∑ ω, p ω*g ω^2 := by
      have e : (fun ds : ℕ → Ω => (∑ i ∈ range (N+1), g (Nat.casesOn i ω ds))^2) =
          fun ds => (g ω^2+2*g ω*∑ i ∈ range N, g (ds i))+(∑ i ∈ range N, g (ds i))^2 := by
        funext ds
        rw [sum_range_succ']
        change ((∑ i ∈ range N, g (ds i))+g ω)^2 = _
        ring
      rw [e,draws_plus,draws_add hs,draws_scale,draws_total hs,h0,ih]; ring
    simp only [h,mul_add,sum_add_distrib,← sum_mul,hs]
    push_cast; ring

theorem mean_square {p : Ω → ℝ} (hs : ∑ ω, p ω = 1) {g : Ω → ℝ} {μ W : ℝ} (hm : ∑ ω, p ω*g ω = μ)
    (hW : ∑ ω, p ω*g ω^2 ≤ W) {N : ℕ} (hN : 0 < N) :
    draws p N (fun s => ((∑ i ∈ range N, g (s i))/N-μ)^2) ≤ W/N := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have e : (fun s : ℕ → Ω => ((∑ i ∈ range N, g (s i))/N-μ)^2) =
      fun s => 1/(N:ℝ)^2*(∑ i ∈ range N, (g (s i)-μ))^2 := by
    funext s
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]; field_simp
  have h0 : ∑ ω, p ω*(g ω-μ) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,hm]; ring
  rw [e,draws_scale,draws_square hs (fun ω => g ω-μ) h0]
  have h1 : ∑ ω, p ω*(g ω-μ)^2 = ∑ ω, p ω*g ω^2-μ^2 := by
    have h2 (ω : Ω) : p ω*(g ω-μ)^2 = p ω*g ω^2-2*μ*(p ω*g ω)+μ^2*p ω := by ring
    simp only [h2,sum_add_distrib,sum_sub_distrib,← mul_sum,hs,hm]; ring
  rw [h1]
  calc _ = (∑ ω, p ω*g ω^2-μ^2)/N := by field_simp
    _ ≤ _ := by gcongr; linarith [sq_nonneg μ]

theorem mean_abs {p : Ω → ℝ} (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) {g : Ω → ℝ} {μ W b : ℝ}
    (hm : ∑ ω, p ω*g ω = μ) (hW : ∑ ω, p ω*g ω^2 ≤ W) {N : ℕ} (hN : 0 < N) (hb : 0 ≤ b)
    (h : W/N ≤ b^2) : draws p N (fun s => |(∑ i ∈ range N, g (s i))/N-μ|) ≤ b :=
  draws_abs hp hs N _ hb ((mean_square hs hm hW hN).trans h)

namespace Field
variable (F : Field Ω A)

/-- Sizes used for the payments and the conditions on them. -/
structure Rates (F : Field Ω A) where
  β : ℝ
  κ : ℝ
  χ : ℝ
  δ : ℝ
  ρ : ℝ
  h : ℝ
  cap : ℝ
  t : ℝ
  N : ℕ
  hβ : 0 < β
  hκ : 0 < κ
  hκ1 : κ ≤ 1/2
  hχ : 0 < χ
  hδ : 0 < δ
  hδ1 : δ ≤ 1
  hρ : 0 ≤ ρ
  hh : 0 < h
  ht : 0 < t
  hN : 0 < N
  cut : ρ ≤ h/2
  cut_small : 5*ρ ≤ 2*κ*β*δ
  cap_high : h ≤ cap
  cap_charge : F.c₂*β ≤ χ*cap
  tiny : 2*F.c₂*h ≤ κ^2*χ*β
  noise₁ : F.k₁^2*F.Γ/N*F.c₂ ≤ χ^2*h
  noise₂ : F.k₁^2*F.Γ/N*(β/χ) ≤ (κ*h/4)^2
  noise₃ : F.k₁^2*F.Γ/N*(β/χ) ≤ (κ*β*δ/5)^2
  noise₄ : F.k₁^2*F.Γ/N*(4*δ*β/h^2+7/h) ≤ χ
  long : (1+2*F.k₂*F.Γ/h)*4 ≤ N
  loss : 13/N+cap*(1+exp (4+6*(1+4*(F.k₂^2*F.Γ*(β/χ))/h^2)/N))/(4*t) ≤ κ/6

variable {F} (Q : F.Rates) {x : A → ℝ}

/-- One estimate of the smaller deep charge. -/
def gain (F : Field Ω A) (x : A → ℝ) (c : A) (ω : Ω) : ℝ := F.rest x ω^2*F.low ω c
/-- One estimate of the larger deep charge minus twice the smaller one. -/
def skew (F : Field Ω A) (x : A → ℝ) (c : A) (ω : Ω) : ℝ := F.rest x ω^2*(F.high ω c-2*F.low ω c)

omit [Nonempty Ω] in
theorem rest_sq (hx : ∀ i, 0 ≤ x i) (ω : Ω) : 0 ≤ F.rest x ω^2 ∧ F.rest x ω^2 ≤ 1 :=
  ⟨sq_nonneg _,pow_le_one₀ (F.rest_nonneg x hx ω) (F.rest_one x hx ω)⟩

omit [Nonempty Ω] in
theorem gain_le (hx : ∀ i, 0 ≤ x i) (c : A) (ω : Ω) : |F.gain x c ω| ≤ F.k₁*F.seen ω c := by
  obtain ⟨h0,h1⟩ := rest_sq (F:=F) hx ω
  unfold gain
  rw [abs_mul,abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (F.low_le ω c)

omit [Nonempty Ω] in
theorem skew_le (hx : ∀ i, 0 ≤ x i) (c : A) (ω : Ω) : |F.skew x c ω| ≤ F.k₂*F.seen ω c := by
  obtain ⟨h0,h1⟩ := rest_sq (F:=F) hx ω
  unfold skew
  rw [abs_mul,abs_of_nonneg h0]
  refine (mul_le_of_le_one_left (abs_nonneg _) h1).trans (le_trans ?_ (F.high_le ω c))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (two_pos : (0:ℝ) < 2)]

omit [Nonempty Ω] in
theorem square_mean {f : Ω → ℝ} {k : ℝ} (_hk : 0 ≤ k) (c : A) (hf : ∀ ω, |f ω| ≤ k*F.seen ω c) :
    ∑ ω, F.p ω*f ω^2 ≤ k^2*F.Γ*F.g c := by
  rw [← F.g_mean,mul_sum]
  refine sum_le_sum fun ω _ => ?_
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (hf ω) 2
  rw [sq_abs] at h1
  have h2 := mul_le_mul_of_nonneg_left (F.seen_le ω c) (F.seen_nonneg ω c)
  have h3 : f ω^2 ≤ k^2*F.Γ*F.seen ω c := by
    nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg k)]
  calc _ ≤ F.p ω*(k^2*F.Γ*F.seen ω c) := mul_le_mul_of_nonneg_left h3 (F.p_nonneg ω)
    _ = _ := by ring

/-- Average of the sizes of the estimates. -/
def score (F : Field Ω A) (N : ℕ) (s : ℕ → Ω) (c : A) : ℝ := (∑ i ∈ range N, F.seen (s i) c)/N
/-- Average of the estimates of the smaller deep charge. -/
def reading (F : Field Ω A) (N : ℕ) (x : A → ℝ) (s : ℕ → Ω) (c : A) : ℝ :=
  (∑ i ∈ range N, F.gain x c (s i))/N

namespace Rates
/-- Size used in the product estimate. -/
def size (x : A → ℝ) (s : ℕ → Ω) (c : A) : ℝ := min Q.cap (F.reading Q.N x s c-Q.ρ)
/-- Payment of a name. -/
def grant (x : A → ℝ) (s s' : ℕ → Ω) (c : A) : ℝ := Q.χ*F.score Q.N s c/Q.β+
  if 1 ≤ x c then x c else if Q.h ≤ F.reading Q.N x s c then
    Q.δ+max (x c-Q.size x s c/(8*Q.β)) 0+
      (1+Q.κ)/(4*Q.β)*min (stake (Q.size x s c) (F.skew x c) Q.N s') Q.t else x c
/-- Its mean over the second group. -/
def middle (x : A → ℝ) (s : ℕ → Ω) (c : A) : ℝ := Q.χ*F.score Q.N s c/Q.β+
  if 1 ≤ x c then x c else if Q.h ≤ F.reading Q.N x s c then
    Q.δ+max (x c-Q.size x s c/(8*Q.β)) 0+
      (1+Q.κ)/(4*Q.β)*draws F.p Q.N (fun s' => min (stake (Q.size x s c) (F.skew x c) Q.N s') Q.t)
      else x c

theorem grant_middle (x : A → ℝ) (s : ℕ → Ω) (c : A) :
    draws F.p Q.N (fun s' => Q.grant x s s' c) = Q.middle x s c := by
  unfold grant middle
  split
  · rw [draws_const F.p_sum]
  · split
    · rw [draws_add F.p_sum,draws_add F.p_sum,draws_scale]
    · rw [draws_const F.p_sum]

variable {Q}

omit [Nonempty Ω] in
theorem size_bounds {s : ℕ → Ω} {c : A} (h : Q.h ≤ F.reading Q.N x s c) :
    Q.h/2 ≤ Q.size x s c ∧ Q.size x s c ≤ Q.cap := by
  have := Q.cut; have := Q.cap_high; have := Q.hh
  exact ⟨le_min (by linarith) (by linarith),min_le_left _ _⟩

omit [Nonempty Ω] in
theorem skew_facts (hx : ∀ i, 0 ≤ x i) (c : A) {r : ℝ} (hr : Q.h/2 ≤ r) :
    0 < r ∧ (∀ ω, |F.skew x c ω| ≤ F.k₂*F.Γ) ∧ (1+F.k₂*F.Γ/r)*4 ≤ Q.N ∧
      ∑ ω, F.p ω*F.skew x c ω = -(2*F.M x c-F.B x c) ∧
      ∑ ω, F.p ω*F.skew x c ω^2 ≤ F.k₂^2*F.Γ*F.g c := by
  have hh := Q.hh
  have hk := F.k₂_nonneg
  have hΓ := F.Γ_nonneg
  have hr0 : 0 < r := by linarith
  refine ⟨hr0,fun ω => (skew_le hx c ω).trans (mul_le_mul_of_nonneg_left (F.seen_le ω c) hk),?_,?_,
    square_mean hk c fun ω => skew_le hx c ω⟩
  · refine le_trans ?_ Q.long
    have : F.k₂*F.Γ/r ≤ 2*F.k₂*F.Γ/Q.h := by
      rw [div_le_div_iff₀ hr0 hh]
      nlinarith [mul_nonneg hk hΓ]
    linarith
  · rw [← F.M_mean x hx,← F.B_mean x hx,mul_sum,← sum_sub_distrib,← sum_neg_distrib]
    exact sum_congr rfl fun ω _ => by unfold skew; ring

theorem bet_upper (hx : ∀ i, 0 ≤ x i) (c : A) {r : ℝ} (hr : Q.h/2 ≤ r) :
    draws F.p Q.N (fun s' => min (stake r (F.skew x c) Q.N s') Q.t) ≤ amount r (2*F.M x c-F.B x c) := by
  obtain ⟨h0,h1,h2,h3,_⟩ := skew_facts (Q:=Q) hx c hr
  exact (draws_mono F.p_nonneg _ fun s => min_le_left _ _).trans
    (stake_upper h0 F.p_nonneg F.p_sum h3 h1 h2 Q.hN)

omit [Nonempty Ω] in
theorem bet_nonneg (hx : ∀ i, 0 ≤ x i) (c : A) {r : ℝ} (hr : Q.h/2 ≤ r) (s' : ℕ → Ω) :
    0 ≤ min (stake r (F.skew x c) Q.N s') Q.t := by
  obtain ⟨h0,h1,h2,_,_⟩ := skew_facts (Q:=Q) hx c hr
  exact le_min (stake_nonneg h0 h1 h2 Q.hN s') Q.ht.le

theorem bet_lower (hx : ∀ i, 0 ≤ x i) (c : A) {r : ℝ} (hr : Q.h/2 ≤ r) (hr2 : r ≤ Q.cap)
    (hg : F.g c ≤ Q.β/Q.χ) : amount r (2*F.M x c-F.B x c) ≤ (1+Q.κ)*
      draws F.p Q.N (fun s' => min (stake r (F.skew x c) Q.N s') Q.t) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := skew_facts (Q:=Q) hx c hr
  have hh := Q.hh
  have ht := Q.ht
  have hN : (0:ℝ) < Q.N := Nat.cast_pos.mpr Q.hN
  have hB := F.B_le x hx c
  have hs0 : 0 ≤ 2*F.M x c-F.B x c := by linarith
  have h5 := stake_lower h0 F.p_nonneg F.p_sum h3 hs0 h1 h2 Q.hN
  have h6 := stake_cut ht h0 F.p_nonneg F.p_sum h3 hs0 h4 Q.hN
  set W := F.k₂^2*F.Γ*F.g c with hW
  have hΓ := F.Γ_nonneg
  have h7 : W/r^2 ≤ 4*(F.k₂^2*F.Γ*(Q.β/Q.χ))/Q.h^2 := by
    have h8 : W ≤ F.k₂^2*F.Γ*(Q.β/Q.χ) := mul_le_mul_of_nonneg_left hg (by positivity)
    have h9 : Q.h^2 ≤ 4*r^2 := by nlinarith
    have h10 : 0 ≤ F.k₂^2*F.Γ*(Q.β/Q.χ) := le_trans (mul_nonneg (by positivity) (F.g_nonneg c)) h8
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc W*Q.h^2 ≤ F.k₂^2*F.Γ*(Q.β/Q.χ)*(4*r^2) := mul_le_mul h8 h9 (by positivity) h10
      _ = _ := by ring
  have h8 : r^2*(1+exp (4+6*(1+W/r^2)/Q.N))/(4*Q.t) ≤
      r*(Q.cap*(1+exp (4+6*(1+4*(F.k₂^2*F.Γ*(Q.β/Q.χ))/Q.h^2)/Q.N))/(4*Q.t)) := by
    rw [mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [show r^2*(1+exp (4+6*(1+W/r^2)/Q.N)) = r*(r*(1+exp (4+6*(1+W/r^2)/Q.N))) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul hr2 ?_ (by positivity) (h0.le.trans hr2)) h0.le
    gcongr
  have h9 := mul_le_mul_of_nonneg_left Q.loss h0.le
  have h10 := amount_low h0.le (2*F.M x c-F.B x c)
  have h11 : r*(13/Q.N) = 13*r/Q.N := by ring
  rw [mul_add,h11] at h9
  have hκ := Q.hκ
  have hκ1 := Q.hκ1
  set D := draws F.p Q.N (fun s' => min (stake r (F.skew x c) Q.N s') Q.t)
  have h12 : (1-Q.κ/2)*amount r (2*F.M x c-F.B x c) ≤ D := by nlinarith
  have h13 := mul_le_mul_of_nonneg_left h12 (show 0 ≤ 1+Q.κ by linarith)
  have h14 : 0 ≤ amount r (2*F.M x c-F.B x c) := by linarith
  nlinarith [mul_nonneg h14 (mul_nonneg hκ.le (show 0 ≤ 1-Q.κ by linarith))]

omit [Nonempty Ω] in
theorem score_nonneg (N : ℕ) (s : ℕ → Ω) (c : A) : 0 ≤ F.score N s c :=
  div_nonneg (sum_nonneg fun _ _ => F.seen_nonneg _ _) (Nat.cast_nonneg _)

theorem score_mean {N : ℕ} (hN : 0 < N) (c : A) : draws F.p N (fun s => F.score N s c) = F.g c := by
  have hN' : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have e : (fun s => F.score N s c) = fun s => 1/(N:ℝ)*∑ i ∈ range N, F.seen (s i) c := by
    funext s; unfold score; ring
  rw [e,draws_scale,draws_total F.p_sum N fun ω => F.seen ω c,F.g_mean]
  field_simp

/-- The variance scale of the readings. -/
def noise (Q : F.Rates) : ℝ := F.k₁^2*F.Γ/Q.N

omit [Nonempty Ω] in
theorem noise_nonneg : 0 ≤ Q.noise := by
  have := F.Γ_nonneg; unfold noise; positivity

theorem reading_square (hx : ∀ i, 0 ≤ x i) (c : A) :
    draws F.p Q.N (fun s => (F.reading Q.N x s c-F.M x c)^2) ≤ Q.noise*F.g c := by
  refine (mean_square F.p_sum (F.M_mean x hx c) (square_mean F.k₁_nonneg c fun ω => gain_le hx c ω)
    Q.hN).trans_eq ?_
  unfold noise; ring

theorem reading_abs (hx : ∀ i, 0 ≤ x i) (c : A) {b : ℝ} (hb : 0 ≤ b) (h : Q.noise*F.g c ≤ b^2) :
    draws F.p Q.N (fun s => |F.reading Q.N x s c-F.M x c|) ≤ b :=
  draws_abs F.p_nonneg F.p_sum _ _ hb ((reading_square hx c).trans h)

omit [Nonempty Ω] in
theorem regular_cap (hx : ∀ i, 0 ≤ x i) {c : A} (hg : F.g c ≤ Q.β/Q.χ) : F.M x c ≤ Q.cap := by
  have h1 := (F.M_top x hx c).trans (F.top_le c)
  have h2 := mul_le_mul_of_nonneg_left hg F.c₂_nonneg
  have h3 : F.c₂*(Q.β/Q.χ) ≤ Q.cap := by
    rw [mul_div_assoc',div_le_iff₀ Q.hχ]; linarith [Q.cap_charge]
  linarith

/-- Lower bound for the mean payment after a reading above the threshold. -/
theorem middle_low (hx : ∀ i, 0 ≤ x i) {c : A} (hg : F.g c ≤ Q.β/Q.χ) (hx1 : x c < 1) {s : ℕ → Ω}
    (h : Q.h ≤ F.reading Q.N x s c) : Q.χ*F.score Q.N s c/Q.β+(Q.δ+x c+
      (amount (Q.size x s c) (2*F.M x c-F.B x c)-Q.size x s c/2)/(4*Q.β)) ≤ Q.middle x s c := by
  have hβ := Q.hβ
  obtain ⟨h1,h2⟩ := size_bounds h
  have h3 := bet_lower hx c h1 h2 hg
  unfold middle
  rw [if_neg (not_le.mpr hx1),if_pos h]
  have h4 := le_max_left (x c-Q.size x s c/(8*Q.β)) 0
  have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1/(4*Q.β) by positivity)
  have e1 : (amount (Q.size x s c) (2*F.M x c-F.B x c)-Q.size x s c/2)/(4*Q.β) =
      1/(4*Q.β)*amount (Q.size x s c) (2*F.M x c-F.B x c)-Q.size x s c/(8*Q.β) := by
    field_simp; ring
  rw [e1]
  have e2 : 1/(4*Q.β)*((1+Q.κ)*draws F.p Q.N
      (fun s' => min (stake (Q.size x s c) (F.skew x c) Q.N s') Q.t)) = (1+Q.κ)/(4*Q.β)*
        draws F.p Q.N (fun s' => min (stake (Q.size x s c) (F.skew x c) Q.N s') Q.t) := by ring
  rw [e2] at h5
  linarith

theorem middle_else {c : A} (hx1 : x c < 1) {s : ℕ → Ω} (h : ¬Q.h ≤ F.reading Q.N x s c) :
    Q.middle x s c = Q.χ*F.score Q.N s c/Q.β+x c := by
  unfold middle; rw [if_neg (not_le.mpr hx1),if_neg h]

omit [Nonempty Ω] in
theorem size_under {s : ℕ → Ω} {c : A} (hM : F.M x c ≤ Q.cap) :
    max (F.M x c-Q.size x s c) 0 ≤ Q.ρ+max (F.M x c-F.reading Q.N x s c) 0 := by
  have := Q.hρ
  have h1 := le_max_left (F.M x c-F.reading Q.N x s c) 0
  have h2 := le_max_right (F.M x c-F.reading Q.N x s c) 0
  refine max_le ?_ (by linarith)
  unfold size
  rcases min_choice Q.cap (F.reading Q.N x s c-Q.ρ) with h | h <;> rw [h] <;> linarith

omit [Nonempty Ω] in
theorem size_over {s : ℕ → Ω} {c : A} :
    max (Q.size x s c-F.M x c) 0 ≤ max (F.reading Q.N x s c-F.M x c) 0 := by
  have := Q.hρ
  refine max_le_max ?_ le_rfl
  have := min_le_right Q.cap (F.reading Q.N x s c-Q.ρ)
  unfold size; linarith

/-- The mean payment is never below the reserve. -/
theorem pay_reserve (hx : ∀ i, 0 ≤ x i) {c : A} (hg : F.g c ≤ Q.β/Q.χ) (hx1 : x c < 1) :
    x c+Q.χ*F.g c/(2*Q.β) ≤ draws F.p Q.N fun s => Q.middle x s c := by
  have hβ := Q.hβ
  have hχ := Q.hχ
  have hg0 := F.g_nonneg c
  have hB0 := F.B_nonneg x hx c
  let e (s : ℕ → Ω) : ℝ := if Q.h ≤ F.M x c then |F.reading Q.N x s c-F.M x c| else 0
  have h1 (s : ℕ → Ω) : (x c+Q.χ/Q.β*F.score Q.N s c)+(-(1/(2*Q.β)))*e s ≤ Q.middle x s c := by
    have e0 : 0 ≤ e s := by simp only [e]; split; exacts [abs_nonneg _,le_rfl]
    have e1 : Q.χ*F.score Q.N s c/Q.β = Q.χ/Q.β*F.score Q.N s c := by ring
    by_cases h : Q.h ≤ F.reading Q.N x s c
    · have h2 := middle_low hx hg hx1 h
      obtain ⟨h3,_⟩ := size_bounds h
      have hh := Q.hh
      have h4 := amount_half (r:=Q.size x s c) (s:=2*F.M x c-F.B x c) (M:=F.M x c) (by linarith)
        (by linarith)
      have h5 := size_under (Q:=Q) (s:=s) (regular_cap (Q:=Q) hx hg)
      have h6 : max (F.M x c-F.reading Q.N x s c) 0 ≤ e s := by
        simp only [e]
        split
        · refine max_le ?_ (abs_nonneg _)
          rw [abs_sub_comm]; exact le_abs_self _
        · rename_i h7; exact max_le (by linarith [not_le.mp h7]) le_rfl
      have h7 : -(2*(Q.ρ+e s)) ≤ amount (Q.size x s c) (2*F.M x c-F.B x c)-Q.size x s c/2 := by
        linarith
      have h8 : -(2*(Q.ρ+e s))/(4*Q.β) ≤
          (amount (Q.size x s c) (2*F.M x c-F.B x c)-Q.size x s c/2)/(4*Q.β) := by gcongr
      have h9 : -(2*(Q.ρ+e s))/(4*Q.β) = -(Q.ρ/(2*Q.β))+(-(1/(2*Q.β)))*e s := by field_simp; ring
      have h10 : Q.ρ/(2*Q.β) ≤ Q.δ := by
        rw [div_le_iff₀ (by positivity)]
        have := Q.cut_small
        have h11 := mul_le_mul_of_nonneg_right Q.hκ1 (mul_pos hβ Q.hδ).le
        nlinarith [mul_pos hβ Q.hδ,Q.hρ]
      rw [e1] at h2
      linarith
    · rw [middle_else hx1 h,e1]
      have : 0 ≤ 1/(2*Q.β)*e s := by positivity
      linarith
  have h2 := draws_mono F.p_nonneg Q.N h1
  rw [draws_plus,draws_add F.p_sum,draws_scale,draws_scale,score_mean Q.hN] at h2
  have h3 : draws F.p Q.N e ≤ Q.χ*F.g c := by
    by_cases h : Q.h ≤ F.M x c
    · have h4 : e = fun s => |F.reading Q.N x s c-F.M x c| := funext fun s => if_pos h
      rw [h4]
      refine reading_abs hx c (by positivity) ?_
      have h5 := (h.trans (F.M_top x hx c)).trans (F.top_le c)
      have h6 := Q.noise₁
      have h7 : Q.noise*F.c₂ ≤ Q.χ^2*(F.c₂*F.g c) :=
        h6.trans (mul_le_mul_of_nonneg_left h5 (sq_nonneg _))
      have hc : 0 < F.c₂ := by
        rcases F.c₂_nonneg.eq_or_lt with h8 | h8
        · rw [← h8,zero_mul] at h5; linarith [Q.hh]
        · exact h8
      have h8 : Q.noise ≤ Q.χ^2*F.g c := le_of_mul_le_mul_right (by linarith) hc
      nlinarith [mul_le_mul_of_nonneg_right h8 hg0]
    · have h4 : e = fun _ => 0 := funext fun s => if_neg h
      rw [h4,draws_const F.p_sum]; positivity
  have h4 : 1/(2*Q.β)*draws F.p Q.N e ≤ 1/(2*Q.β)*(Q.χ*F.g c) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have e1 : Q.χ/Q.β*F.g c = Q.χ*F.g c/(2*Q.β)+1/(2*Q.β)*(Q.χ*F.g c) := by field_simp; ring
  linarith

/-- The mean payment of a name with a large deep charge. -/
theorem pay_large (hx : ∀ i, 0 ≤ x i) {c : A} (hg : F.g c ≤ Q.β/Q.χ) (hx1 : x c < 1)
    (hM : 2*Q.h ≤ F.M x c) :
    (1-Q.κ)*(x c+Q.δ+(amount (F.M x c) (2*F.M x c-F.B x c)-F.M x c/2)/(4*Q.β)) ≤
      draws F.p Q.N fun s => Q.middle x s c := by
  have hβ := Q.hβ
  have hh := Q.hh
  have hδ := Q.hδ
  have hκ := Q.hκ
  have hB0 := F.B_nonneg x hx c
  have hB := F.B_le x hx c
  have hM0 := F.M_nonneg hx c
  obtain ⟨Y,hY⟩ : ∃ Y, Y = Q.δ+(amount (F.M x c) (2*F.M x c-F.B x c)-F.M x c/2)/(4*Q.β) := ⟨_,rfl⟩
  have hYδ : Q.δ ≤ Y := by
    have h1 := amount_half (s:=2*F.M x c-F.B x c) (M:=F.M x c) hM0 (by linarith)
    rw [sub_self,max_self,mul_zero,sub_zero] at h1
    rw [hY]
    exact le_add_of_nonneg_right (div_nonneg (by linarith) (by positivity))
  have h1 (s : ℕ → Ω) : (x c+Y-5*Q.ρ/(4*Q.β))+(-(5/(4*Q.β)+Y/Q.h))*|F.reading Q.N x s c-F.M x c| ≤
      Q.middle x s c := by
    have hs0 : 0 ≤ Q.χ*F.score Q.N s c/Q.β :=
      div_nonneg (mul_nonneg Q.hχ.le (score_nonneg _ _ _)) hβ.le
    have ha := abs_nonneg (F.reading Q.N x s c-F.M x c)
    have hρ := Q.hρ
    by_cases h : Q.h ≤ F.reading Q.N x s c
    · have h2 := middle_low hx hg hx1 h
      obtain ⟨h3,_⟩ := size_bounds h
      have h4 := amount_lower (r:=Q.size x s c) (M:=F.M x c) (s:=2*F.M x c-F.B x c) (by linarith)
        (by linarith)
      have h5 := size_under (Q:=Q) (s:=s) (regular_cap (Q:=Q) hx hg)
      have h6 := size_over (Q:=Q) (x:=x) (s:=s) (c:=c)
      have h7 : max (F.M x c-F.reading Q.N x s c) 0+max (F.reading Q.N x s c-F.M x c) 0 =
          |F.reading Q.N x s c-F.M x c| := by
        rcases le_total (F.reading Q.N x s c) (F.M x c) with h8 | h8
        · rw [max_eq_left (by linarith),max_eq_right (by linarith),abs_of_nonpos (by linarith)]; ring
        · rw [max_eq_right (by linarith),max_eq_left (by linarith),abs_of_nonneg (by linarith)]; ring
      have h8 := le_max_left (Q.size x s c-F.M x c) 0
      have h9 := le_max_right (F.reading Q.N x s c-F.M x c) 0
      have h10 : amount (F.M x c) (2*F.M x c-F.B x c)-F.M x c/2-
          5*(Q.ρ+|F.reading Q.N x s c-F.M x c|) ≤
          amount (Q.size x s c) (2*F.M x c-F.B x c)-Q.size x s c/2 := by linarith
      have h11 : (amount (F.M x c) (2*F.M x c-F.B x c)-F.M x c/2-
          5*(Q.ρ+|F.reading Q.N x s c-F.M x c|))/(4*Q.β) ≤
          (amount (Q.size x s c) (2*F.M x c-F.B x c)-Q.size x s c/2)/(4*Q.β) := by gcongr
      have h12 : (amount (F.M x c) (2*F.M x c-F.B x c)-F.M x c/2-
          5*(Q.ρ+|F.reading Q.N x s c-F.M x c|))/(4*Q.β) =
          Y-Q.δ-5*Q.ρ/(4*Q.β)-5/(4*Q.β)*|F.reading Q.N x s c-F.M x c| := by rw [hY]; ring
      have h13 : 0 ≤ Y/Q.h*|F.reading Q.N x s c-F.M x c| :=
        mul_nonneg (div_nonneg (by linarith) hh.le) ha
      linarith
    · rw [middle_else hx1 h]
      have h2 : Q.h ≤ |F.reading Q.N x s c-F.M x c| := by
        rw [abs_sub_comm]; exact le_trans (by linarith [not_le.mp h]) (le_abs_self _)
      have h3 : Y ≤ Y/Q.h*|F.reading Q.N x s c-F.M x c| := by
        calc Y = Y/Q.h*Q.h := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) hh.le)
      have h4 : 0 ≤ 5/(4*Q.β)*|F.reading Q.N x s c-F.M x c| := by positivity
      have h5 : 0 ≤ 5*Q.ρ/(4*Q.β) := by positivity
      linarith
  have h2 := draws_mono F.p_nonneg Q.N h1
  rw [draws_add F.p_sum,draws_scale] at h2
  set E := draws F.p Q.N (fun s => |F.reading Q.N x s c-F.M x c|)
  have hn : Q.noise*F.g c ≤ Q.noise*(Q.β/Q.χ) := mul_le_mul_of_nonneg_left hg noise_nonneg
  have h3 : E ≤ Q.κ*Q.h/4 := reading_abs hx c (by positivity) (hn.trans Q.noise₂)
  have h4 : E ≤ Q.κ*Q.β*Q.δ/5 := reading_abs hx c (by positivity) (hn.trans Q.noise₃)
  have h5 : 5/(4*Q.β)*E ≤ Q.κ*Q.δ/4 := by
    calc _ ≤ 5/(4*Q.β)*(Q.κ*Q.β*Q.δ/5) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by field_simp
  have h6 : Y/Q.h*E ≤ Q.κ*Y/4 := by
    calc _ ≤ Y/Q.h*(Q.κ*Q.h/4) := mul_le_mul_of_nonneg_left h3 (div_nonneg (by linarith) hh.le)
      _ = _ := by field_simp
  have h7 : 5*Q.ρ/(4*Q.β) ≤ Q.κ*Q.δ/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [Q.cut_small]
  have h8 := mul_le_mul_of_nonneg_left hYδ hκ.le
  have h9 := mul_nonneg hκ.le (hx c)
  have e : x c+Q.δ+(amount (F.M x c) (2*F.M x c-F.B x c)-F.M x c/2)/(4*Q.β) = x c+Y := by rw [hY]; ring
  rw [e]
  linarith

theorem middle_score (hx : ∀ i, 0 ≤ x i) (s : ℕ → Ω) (c : A) :
    Q.χ*F.score Q.N s c/Q.β+(if 1 ≤ x c then x c else 0) ≤ Q.middle x s c := by
  have hβ := Q.hβ
  have hκ := Q.hκ
  unfold middle
  split
  · exact le_rfl
  · split
    · rename_i h
      have h1 : 0 ≤ draws F.p Q.N
          (fun s' => min (stake (Q.size x s c) (F.skew x c) Q.N s') Q.t) := by
        rw [← draws_const F.p_sum Q.N 0]
        exact draws_mono F.p_nonneg _ fun s' => bet_nonneg hx c (size_bounds h).1 s'
      have h2 := le_max_right (x c-Q.size x s c/(8*Q.β)) 0
      have h3 : 0 ≤ (1+Q.κ)/(4*Q.β)*draws F.p Q.N
          (fun s' => min (stake (Q.size x s c) (F.skew x c) Q.N s') Q.t) := by positivity
      linarith [Q.hδ]
    · linarith [hx c]

/-- Names with a large size or a full reserve are paid in full. -/
theorem pay_full (hx : ∀ i, 0 ≤ x i) {c : A} (h : Q.β/Q.χ < F.g c ∨ 1 ≤ x c) :
    1 ≤ draws F.p Q.N fun s => Q.middle x s c := by
  have hβ := Q.hβ
  have hχ := Q.hχ
  have h1 := draws_mono F.p_nonneg Q.N fun s => middle_score (Q:=Q) hx s c
  have e : (fun s => Q.χ*F.score Q.N s c/Q.β+(if 1 ≤ x c then x c else 0)) =
      fun s => (if 1 ≤ x c then x c else 0)+Q.χ/Q.β*F.score Q.N s c := by funext s; ring
  rw [e,draws_add F.p_sum,draws_scale,score_mean Q.hN] at h1
  refine le_trans ?_ h1
  have h2 : 0 ≤ Q.χ/Q.β*F.g c := by have := F.g_nonneg c; positivity
  rcases h with h | h
  · have h3 : Q.χ/Q.β*(Q.β/Q.χ) ≤ Q.χ/Q.β*F.g c := mul_le_mul_of_nonneg_left h.le (by positivity)
    have h4 : Q.χ/Q.β*(Q.β/Q.χ) = 1 := by field_simp
    have h5 : 0 ≤ if 1 ≤ x c then x c else 0 := by split; exacts [hx c,le_rfl]
    linarith
  · rw [if_pos h]; linarith

theorem pay_min (hx : ∀ i, 0 ≤ x i) (c : A) : min 1 (x c) ≤ draws F.p Q.N fun s => Q.middle x s c := by
  by_cases h : Q.β/Q.χ < F.g c ∨ 1 ≤ x c
  · exact (min_le_left _ _).trans (pay_full hx h)
  · rw [not_or,not_lt,not_le] at h
    have h1 := pay_reserve hx h.1 h.2
    have h2 : 0 ≤ Q.χ*F.g c/(2*Q.β) :=
      div_nonneg (mul_nonneg Q.hχ.le (F.g_nonneg c)) (by linarith [Q.hβ])
    exact (min_le_right _ _).trans (by linarith)

#print axioms JointRanks.Field.Rates.pay_large
#print axioms JointRanks.Field.Rates.pay_min
end Rates
end Field
end JointRanks
