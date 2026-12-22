import DeepProbe
import Pilot
import ReserveRule

/-! The charges of a deep plan for a profile of ballots meet the conditions of the rule. -/
noncomputable section
namespace JointRanks
open Finset Real

section Convexity
variable {A : Type} {s : Set (A → ℝ)}

theorem cone_convex : Convex ℝ {x : A → ℝ | ∀ i, 0 ≤ x i} := by
  intro x hx y hy a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem mean_convex {N : ℕ} (hs : Convex ℝ s) {f : Fin N → (A → ℝ) → ℝ} (h : ∀ i, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s fun x => (∑ i, f i x)/N := by
  refine ⟨hs,fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := sum_le_sum fun i (_ : i ∈ univ) => (h i).2 hx hy ha hb hab
  simp only [smul_eq_mul,sum_add_distrib,← mul_sum] at h1 ⊢
  have h2 : (a*∑ i, f i x+b*∑ i, f i y)/N = a*((∑ i, f i x)/N)+b*((∑ i, f i y)/N) := by ring
  rw [← h2]; gcongr

theorem plus_convex (hs : Convex ℝ s) {l : (A → ℝ) → ℝ}
    (hl : ∀ (x y : A → ℝ) (a b : ℝ), l (a•x+b•y) = a*l x+b*l y) :
    ConvexOn ℝ s fun x => max (1-l x) 0 := by
  refine ⟨hs,fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul,hl]
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (1-l x) 0) ha
  have h2 := mul_le_mul_of_nonneg_left (le_max_left (1-l y) 0) hb
  exact max_le (by linarith) (add_nonneg (mul_nonneg ha (le_max_right _ _))
    (mul_nonneg hb (le_max_right _ _)))

theorem scale_convex {f : (A → ℝ) → ℝ} (hf : ConvexOn ℝ s f) {t : ℝ} (ht : 0 ≤ t) :
    ConvexOn ℝ s fun x => f x*t := by
  have h := hf.smul ht
  refine h.congr fun x _ => ?_
  simp only [smul_eq_mul,mul_comm]

/-- A squared convex function divided by an affine one. -/
theorem ratio_convex {f g : (A → ℝ) → ℝ} (hf : ConvexOn ℝ s f) (h0 : ∀ x ∈ s, 0 ≤ f x)
    (hg : ∀ x ∈ s, 0 < g x)
    (hl : ∀ (x y : A → ℝ) (a b : ℝ), a+b = 1 → g (a•x+b•y) = a*g x+b*g y) :
    ConvexOn ℝ s fun x => f x^2/g x := by
  refine ⟨hf.1,fun x hx y hy a b ha hb hab => ?_⟩
  have h1 := hf.2 hx hy ha hb hab
  have h2 := h0 _ (hf.1 hx hy ha hb hab)
  have g1 := hg x hx
  have g2 := hg y hy
  have g3 := hg _ (hf.1 hx hy ha hb hab)
  simp only [smul_eq_mul] at h1 ⊢
  rw [hl x y a b hab] at g3 ⊢
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ h2 h1 2) g3.le).trans ?_
  have e : a*(f x^2/g x)+b*(f y^2/g y) = (a*f x^2*g y+b*f y^2*g x)/(g x*g y) := by field_simp
  rw [e,div_le_div_iff₀ g3 (by positivity)]
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (f x*g y-f y*g x))]

theorem square_convex {f : (A → ℝ) → ℝ} (hf : ConvexOn ℝ s f) (h0 : ∀ x ∈ s, 0 ≤ f x) :
    ConvexOn ℝ s fun x => f x^2 := by
  have h := ratio_convex (g:=fun _ => 1) hf h0 (fun _ _ => one_pos) fun _ _ a b h => by linarith
  simpa using h
end Convexity

namespace Degree.Plan
open JointRanks.Reading
variable {m : ℕ} [NeZero m] (D : Plan m)

/-- Law of one record: the ballot of a random voter and the random questions. -/
def law {N : ℕ} (P : Fin N → Ballot m) (z : D.Record) : ℝ :=
  (∑ i, if P i = z.1 then 1 else 0)/N*D.stepW z.2

variable {N : ℕ} (P : Fin N → Ballot m)

omit [NeZero m] in
theorem law_nonneg (z : D.Record) : 0 ≤ D.law P z :=
  mul_nonneg (div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (Nat.cast_nonneg _))
    (D.stepW_nonneg _)

omit [NeZero m] in
theorem law_mean (F : D.Record → ℝ) :
    ∑ z, D.law P z*F z = (∑ i, ∑ ω, D.stepW ω*F (P i,ω))/N := by
  rw [Fintype.sum_prod_type]
  have h1 (B : Ballot m) : ∑ ω, D.law P (B,ω)*F (B,ω) =
      ∑ i, (if P i = B then (∑ ω, D.stepW ω*F (B,ω))/N else 0) := by
    unfold law
    dsimp only
    have h2 (i : Fin N) : (if P i = B then (∑ ω, D.stepW ω*F (B,ω))/N else 0) =
        (if P i = B then 1 else 0)*((∑ ω, D.stepW ω*F (B,ω))/N) := by split <;> simp
    simp only [h2]
    rw [← sum_mul,mul_div_assoc',mul_sum,sum_div]
    exact sum_congr rfl fun ω _ => by ring
  simp only [h1]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_ite_eq]; simp

omit [NeZero m] in
theorem law_total (hN : 0 < N) : ∑ z, D.law P z = 1 := by
  have h := D.law_mean P fun _ => 1
  simp only [mul_one,D.step_total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [h]; exact div_self (Nat.cast_ne_zero.mpr hN.ne')

omit [NeZero m] in
/-- Draws of records and draws of voters give the same means. -/
theorem law_draws [Nonempty (Fin N)] (t : ℕ) (f : (ℕ → D.Record) → ℝ)
    (hf : ∀ s s' : ℕ → D.Record, (∀ k < t, s k = s' k) → f s = f s') :
    draws (D.law P) t f = draws (D.drawW N) t fun s => f fun k => D.shown P (s k) := by
  induction t generalizing f with
  | zero => exact hf _ _ fun k hk => absurd hk (Nat.not_lt_zero k)
  | succ t ih =>
    rw [draws,draws,D.law_mean P fun z => draws (D.law P) t fun ds => f fun i => Nat.casesOn i z ds,
      D.drawW_mean fun z => draws (D.drawW N) t fun ds => f fun k =>
        D.shown P ((fun i => Nat.casesOn i z ds : ℕ → Fin N × D.Step) k)]
    refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => sum_congr rfl fun ω _ => congrArg _ ?_)
    rw [ih _ fun s s' h => hf _ _ fun k hk => by
      cases k with
      | zero => rfl
      | succ k => exact h k (by omega)]
    refine congrArg _ (funext fun ds => congrArg f (funext fun k => ?_))
    cases k <;> rfl

/-- Degrees, bounds for the estimates and scales used with a plan. -/
structure Tune (D : Plan m) where
  q : ℕ
  C₁ : ℝ
  C₂ : ℝ
  ρ : ℝ
  ς : ℝ
  hq : 0 < q
  hqn : 2*q ≤ D.n+1
  hC₁ : 0 ≤ C₁
  hC₂ : 0 ≤ C₂
  hρ : 0 ≤ ρ
  hς : 0 < ς
  hς1 : ς ≤ 1
  ratio : ∀ i < D.b, (D.cut (i+1):ℝ) ≤ ρ*D.cut i
  coef₁ : ∀ i ≤ D.n, |bern D.n q i| ≤ C₁/((i:ℝ)+1)
  coef₂ : ∀ i ≤ D.n, |bern D.n (2*q) i| ≤ C₂/((i:ℝ)+1)

variable {D} (Z : D.Tune) (S : Finset (Fin m))

/-- Means of the estimates at one ballot. -/
def Tune.lo (B : Ballot m) (c : Fin m) : ℝ := D.heft S B c*(kernel Z.q (D.point S B c)/2)
def Tune.hi (B : Ballot m) (c : Fin m) : ℝ := D.heft S B c*kernel (2*Z.q) (D.point S B c)
def Tune.co (B : Ballot m) (c : Fin m) : ℝ :=
  D.heft S B c*(1/((2*Z.q:ℕ):ℝ)^2/D.point S B c)
def Tune.sz (_ : D.Tune) (S : Finset (Fin m)) (B : Ballot m) (c : Fin m) : ℝ :=
  D.heft S B c*inverse D.n (D.point S B c)

variable {Z S}

theorem Tune.facts (B : Ballot m) (c : Fin m) : 0 ≤ Z.hi S B c ∧ Z.hi S B c ≤ 2*Z.lo S B c ∧
    Z.lo S B c ≤ 2*Z.co S B c ∧ Z.lo S B c^2 = Z.co S B c*(2*Z.lo S B c-Z.hi S B c) ∧
    0 ≤ Z.co S B c ∧ Z.lo S B c ≤ (1+D.n/(Z.q:ℝ)^2)/2*Z.sz S B c ∧
    Z.sz S B c ≤ ((2*Z.q:ℕ):ℝ)^2/((D.n:ℝ)+1)*Z.co S B c := by
  obtain ⟨p1,p2,p3,_⟩ := D.point_facts S B c
  obtain ⟨k1,k2,k3,k4⟩ := kernel_pair Z.hq p1 p2
  have hv : (0:ℝ) < ((2*Z.q:ℕ):ℝ) := Nat.cast_pos.mpr (by have := Z.hq; omega)
  unfold lo hi co sz
  set t := D.heft S B c
  set x := D.point S B c
  refine ⟨mul_nonneg p3 k1,?_,?_,?_,by positivity,?_,?_⟩
  · have := mul_le_mul_of_nonneg_left k2 p3; linarith
  · have := mul_le_mul_of_nonneg_left k3 p3; linarith
  · rw [mul_pow,k4]; ring
  · have := mul_le_mul_of_nonneg_left (kernel_inverse (n:=D.n) Z.hq p1.le p2) p3; linarith
  · have h1 := mul_le_mul_of_nonneg_left (inverse_upper D.n p1 p2) p3
    refine h1.trans_eq ?_
    field_simp

theorem Tune.lo_nonneg (B : Ballot m) (c : Fin m) : 0 ≤ Z.lo S B c := by
  obtain ⟨h1,h2,_⟩ := Tune.facts (Z:=Z) (S:=S) B c; linarith

theorem Tune.co_sum (B : Ballot m) : ∑ c, Z.co S B c ≤ 4*D.deepL Z.ρ (2*Z.q) := by
  have hv : (0:ℝ) < ((2*Z.q:ℕ):ℝ) := Nat.cast_pos.mpr (by have := Z.hq; omega)
  have h1 := D.heft_sum S B Z.hρ Z.ratio
  have e : ∑ c, Z.co S B c = 1/((2*Z.q:ℕ):ℝ)^2*∑ c, D.heft S B c/D.point S B c := by
    rw [mul_sum]; exact sum_congr rfl fun c _ => by unfold Tune.co; ring
  rw [e]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1/((2*Z.q:ℕ):ℝ)^2 by positivity)
  have h3 : 4*D.deepL Z.ρ (2*Z.q) = 1/(D.cut 0:ℝ)+1/((2*Z.q:ℕ):ℝ)^2*(Z.ρ*H (D.cut D.b)) := by
    unfold deepL; ring
  rw [h3]
  have : (0:ℝ) ≤ 1/(D.cut 0:ℝ) := by positivity
  linarith

/-- Cost of the first ranks as a list cost. -/
theorem head_cost (B : Ballot m) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∑ a, y a*sampleCharge D.h B y a = prefixCost 1 1 ((List.range D.h).map (ranked B y)) := by
  have hz (i) : 0 ≤ ranked B y i := hy _
  have hhm : D.h+0 ≤ m := by rw [add_zero]; exact D.head_le
  have h := split_cost (D:=1) hz hhm
  rw [tailCost,range_zero,sum_empty,add_zero,← Fin.sum_univ_eq_sum_range] at h
  rw [← h,← Equiv.sum_comp B]
  simp [sampleCharge,bill,ranked]

theorem head_total (B : Ballot m) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    ∑ a, sampleCharge D.h B y a ≤ D.h := by
  have h1 (a : Fin m) : sampleCharge D.h B y a ≤ if B.symm a ∈ ranksIn m 0 D.h then 1 else 0 := by
    split
    · exact (rank_bounds (by decide) (fun i => hy _)).2
    · rename_i h
      rw [sample_outside y a fun h2 => h (by simp [ranksIn,h2])]
  refine (sum_le_sum fun a _ => h1 a).trans_eq ?_
  rw [Equiv.sum_comp B.symm fun r => if r ∈ ranksIn m 0 D.h then (1:ℝ) else 0,sum_ite_mem,univ_inter,
    sum_const,ranksIn_card D.head_le,nsmul_eq_mul,mul_one,Nat.sub_zero]

theorem ballot_value (B : Ballot m) {y : Fin m → ℝ} (hy : ∀ i, 0 ≤ y i) :
    2*∑ a, y a*sampleCharge D.h B y a+1/4*∑ a, D.rest B y^2*Z.co S B a ≤
      2*V (D.deepL Z.ρ (2*Z.q)/2) := by
  have h1 := price_bound (L:=D.deepL Z.ρ (2*Z.q)/2) (xs:=(List.range D.h).map (ranked B y)) fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx; exact hy _
  rw [list_collected,← head_cost B hy] at h1
  have h2 := mul_le_mul_of_nonneg_left (Tune.co_sum (Z:=Z) (S:=S) B) (sq_nonneg (D.rest B y))
  rw [← mul_sum]
  change _+_*D.rest B y^2 ≤ _ at h1
  linarith

theorem collected_linear (B : Ballot m) (k : ℕ) (x y : Fin m → ℝ) (a b : ℝ) :
    collected (ranked B (a•x+b•y)) k = a*collected (ranked B x) k+b*collected (ranked B y) k := by
  unfold collected ranked
  rw [mul_sum,mul_sum,← sum_add_distrib]
  rfl

theorem rest_convex (B : Ballot m) : ConvexOn ℝ {x : Fin m → ℝ | ∀ i, 0 ≤ x i} (D.rest B) :=
  plus_convex cone_convex (l:=fun x => collected (ranked B x) D.h)
    fun x y a b => collected_linear B D.h x y a b

theorem head_convex (B : Ballot m) (c : Fin m) :
    ConvexOn ℝ {x : Fin m → ℝ | ∀ i, 0 ≤ x i} fun x => sampleCharge D.h B x c := by
  by_cases h : (B.symm c).val < D.h
  · have h1 := scale_convex (plus_convex cone_convex
      (l:=fun x => collected (ranked B x) ((B.symm c).val+1)) fun x y a b =>
      collected_linear B ((B.symm c).val+1) x y a b) (t:=1/(((B.symm c).val:ℝ)+1)) (by positivity)
    refine h1.congr fun x _ => ?_
    dsimp only
    rw [sample_inside x c h]; ring
  · refine (convexOn_const 0 cone_convex).congr fun x _ => ?_
    exact (sample_outside x c h).symm

/-- The missing weight after a fraction of the own reserve. -/
theorem gap_convex (B : Ballot m) {ς : ℝ} (hς : 0 ≤ ς) (c : Fin m) :
    ConvexOn ℝ {x : Fin m → ℝ | ∀ i, 0 ≤ x i} fun x => max (D.rest B x-ς*x c) 0 := by
  have h1 := plus_convex (s:={x : Fin m → ℝ | ∀ i, 0 ≤ x i}) cone_convex
    (l:=fun x => collected (ranked B x) D.h+ς*x c) fun x y a b => by
      rw [collected_linear]; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  refine h1.congr fun x hx => ?_
  have hxc : 0 ≤ ς*x c := mul_nonneg hς (hx c)
  unfold rest
  dsimp only
  rcases le_total (1-collected (ranked B x) D.h) 0 with h | h
  · rw [max_eq_right h,max_eq_right (by linarith),max_eq_right (by linarith)]
  · rw [max_eq_left h]; congr 1; ring

variable (Z S)

/-- The charges, their estimates and their means. -/
def deepField (hN : 0 < N) : Field D.Record (Fin m) where
  p := D.law P
  first x z c := sampleCharge D.h z.1 x c
  rest x z := D.rest z.1 x
  seen z c := D.touch S z.1 (fun e => 1/((e:ℝ)+1)) z.2 c
  low z c := D.touch S z.1 (fun e => bern D.n Z.q e/2) z.2 c
  high z c := D.touch S z.1 (fun e => bern D.n (2*Z.q) e) z.2 c
  a x c := (∑ i, sampleCharge D.h (P i) x c)/N
  M x c := (∑ i, D.rest (P i) x^2*Z.lo S (P i) c)/N
  B x c := (∑ i, D.rest (P i) x^2*Z.hi S (P i) c)/N
  C x c := (∑ i, D.rest (P i) x^2*Z.co S (P i) c)/N
  part x c := (∑ i, max (D.rest (P i) x-Z.ς*x c) 0^2*Z.lo S (P i) c)/N
  top c := (∑ i, Z.lo S (P i) c)/N
  g c := (∑ i, Z.sz S (P i) c)/N
  k₁ := Z.C₁/2
  k₂ := Z.C₂+Z.C₁
  c₂ := (1+D.n/(Z.q:ℝ)^2)/2
  Γ := D.b/D.u
  G₁ := ((2*Z.q:ℕ):ℝ)^2/((D.n:ℝ)+1)*(4*D.deepL Z.ρ (2*Z.q))
  L₁ := 4*D.deepL Z.ρ (2*Z.q)
  U₀ := D.h
  U₁ := D.b
  U₂ := D.u
  V₀ := 2*V (D.deepL Z.ρ (2*Z.q)/2)
  ς := Z.ς
  p_nonneg := D.law_nonneg P
  p_sum := D.law_total P hN
  cap_pos := Z.hς
  cap_one := Z.hς1
  k₁_nonneg := by have := Z.hC₁; positivity
  k₂_nonneg := add_nonneg Z.hC₂ Z.hC₁
  c₂_nonneg := by positivity
  Γ_nonneg := by positivity
  first_nonneg x hx z c := (rank_bounds (by decide) (fun i => hx _)).1
  first_one x hx z c := (rank_bounds (by decide) (fun i => hx _)).2
  first_zero x hx z c h1 := by
    by_cases hi : (z.1.symm c).val < D.h
    · rw [sample_inside x c hi]
      have hc : x c ≤ collected (ranked z.1 x) ((z.1.symm c).val+1) := by
        rw [collected,sum_range_succ]
        have hp := collected_nonneg (z:=ranked z.1 x) (fun _ => hx _) (z.1.symm c).val
        simp only [ranked,pos_fin,Equiv.apply_symm_apply]
        exact le_add_of_nonneg_left hp
      rw [max_eq_right (by linarith),zero_div]
    · exact sample_outside x c hi
  first_square x hx z := D.head_square z.1 hx
  first_sum x hx z := head_total z.1 hx
  rest_nonneg x hx z := (D.rest_bounds z.1 hx).1
  rest_one x hx z := (D.rest_bounds z.1 hx).2
  seen_nonneg z c := (D.touch_size z.2 c).1
  seen_le z c := (D.touch_size z.2 c).2.trans (by split; exacts [le_rfl,by positivity])
  seen_sum z := D.touch_total z.2
  seen_card z := D.touch_card z.2
  low_le z c := D.touch_abs (fun e he => by
    rw [abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
    have := Z.coef₁ e he
    calc _ ≤ Z.C₁/((e:ℝ)+1)/2 := by gcongr
      _ = _ := by ring) z.2 c
  high_le z c := by
    have h1 := D.touch_abs (S:=S) (B:=z.1) (g:=fun e => bern D.n (2*Z.q) e) (K:=Z.C₂)
      (fun e he => (Z.coef₂ e he).trans_eq (by ring)) z.2 c
    have h2 := D.touch_abs (S:=S) (B:=z.1) (g:=fun e => bern D.n Z.q e/2) (K:=Z.C₁/2) (fun e he => by
      rw [abs_div,abs_of_pos (two_pos : (0:ℝ) < 2)]
      have := Z.coef₁ e he
      calc _ ≤ Z.C₁/((e:ℝ)+1)/2 := by gcongr
        _ = _ := by ring) z.2 c
    linarith
  a_mean x hx c := by
    rw [D.law_mean P fun z => sampleCharge D.h z.1 x c]
    simp only [← sum_mul,D.step_total,one_mul]
  M_mean x hx c := by
    rw [D.law_mean P fun z => D.rest z.1 x^2*D.touch S z.1 (fun e => bern D.n Z.q e/2) z.2 c]
    refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => ?_)
    obtain ⟨p1,p2,p3,_,p5,_⟩ := D.point_facts S (P i) c
    have h1 := p5 fun e => bern D.n Z.q e/2
    have h2 := bern_closed (n:=D.n) Z.hq (by have := Z.hqn; omega) p1.le p2
    have h3 : ∑ e ∈ range (D.n+1), chance D.n (D.point S (P i) c) e*(bern D.n Z.q e/2) =
        kernel Z.q (D.point S (P i) c)/2 := by
      rw [← h2,sum_div]; exact sum_congr rfl fun e _ => by ring
    rw [h3] at h1
    unfold Tune.lo
    rw [← h1,mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  B_mean x hx c := by
    rw [D.law_mean P fun z => D.rest z.1 x^2*D.touch S z.1 (fun e => bern D.n (2*Z.q) e) z.2 c]
    refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => ?_)
    obtain ⟨p1,p2,p3,_,p5,_⟩ := D.point_facts S (P i) c
    have h1 := p5 fun e => bern D.n (2*Z.q) e
    rw [bern_closed (n:=D.n) (by have := Z.hq; omega) Z.hqn p1.le p2] at h1
    unfold Tune.hi
    rw [← h1,mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  part_mean x hx c := by
    rw [D.law_mean P fun z => max (D.rest z.1 x-Z.ς*x c) 0^2*
      D.touch S z.1 (fun e => bern D.n Z.q e/2) z.2 c]
    refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => ?_)
    obtain ⟨p1,p2,p3,_,p5,_⟩ := D.point_facts S (P i) c
    have h1 := p5 fun e => bern D.n Z.q e/2
    have h2 := bern_closed (n:=D.n) Z.hq (by have := Z.hqn; omega) p1.le p2
    have h3 : ∑ e ∈ range (D.n+1), chance D.n (D.point S (P i) c) e*(bern D.n Z.q e/2) =
        kernel Z.q (D.point S (P i) c)/2 := by
      rw [← h2,sum_div]; exact sum_congr rfl fun e _ => by ring
    rw [h3] at h1
    unfold Tune.lo
    rw [← h1,mul_sum]
    exact sum_congr rfl fun ω _ => by ring
  g_mean c := by
    rw [D.law_mean P fun z => D.touch S z.1 (fun e => 1/((e:ℝ)+1)) z.2 c]
    refine congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => ?_)
    exact (D.point_facts S (P i) c).2.2.2.2.1 fun e => 1/((e:ℝ)+1)
  B_nonneg x hx c := div_nonneg (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
    (Tune.facts (P i) c).1) (Nat.cast_nonneg _)
  B_le x hx c := by
    rw [mul_div_assoc',mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    have := mul_le_mul_of_nonneg_left (Tune.facts (Z:=Z) (S:=S) (P i) c).2.1 (sq_nonneg (D.rest (P i) x))
    linarith
  C_nonneg x hx c := div_nonneg (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
    (Tune.facts (P i) c).2.2.2.2.1) (Nat.cast_nonneg _)
  double x hx c := by
    have h1 := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (r:=fun i => D.rest (P i) x^2*Z.lo S (P i) c)
      (f:=fun i => D.rest (P i) x^2*Z.co S (P i) c)
      (g:=fun i => D.rest (P i) x^2*(2*Z.lo S (P i) c-Z.hi S (P i) c))
      (fun i _ => mul_nonneg (sq_nonneg _) (Tune.facts (P i) c).2.2.2.2.1)
      (fun i _ => mul_nonneg (sq_nonneg _) (by linarith [(Tune.facts (Z:=Z) (S:=S) (P i) c).2.1]))
      (fun i _ => le_of_eq (by rw [mul_pow,(Tune.facts (P i) c).2.2.2.1]; ring))
    have e : ∑ i, D.rest (P i) x^2*(2*Z.lo S (P i) c-Z.hi S (P i) c) =
        2*∑ i, D.rest (P i) x^2*Z.lo S (P i) c-∑ i, D.rest (P i) x^2*Z.hi S (P i) c := by
      rw [mul_sum,← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [e] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1/(N:ℝ)^2 by positivity)
    calc _ = (∑ i, D.rest (P i) x^2*Z.lo S (P i) c)^2*(1/(N:ℝ)^2) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  part_nonneg x hx c := div_nonneg (sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
    (Tune.lo_nonneg (P i) c)) (Nat.cast_nonneg _)
  part_le x hx c := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ ?_) 2)
      (Tune.lo_nonneg (P i) c)
    · exact sub_le_self _ (mul_nonneg Z.hς.le (hx c))
    · exact (D.rest_bounds (P i) hx).1
  part_ge x hx c h1 := by
    rw [mul_div_assoc',mul_div_assoc',← add_div,mul_sum,mul_sum,← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    have h2 := Tune.lo_nonneg (Z:=Z) (S:=S) (P i) c
    have h3 : D.rest (P i) x^2 ≤ (1+Z.ς)*max (D.rest (P i) x-Z.ς*x c) 0^2+2*Z.ς := by
      have h4 := le_max_left (D.rest (P i) x-Z.ς*x c) 0
      have h5 := le_max_right (D.rest (P i) x-Z.ς*x c) 0
      set y := max (D.rest (P i) x-Z.ς*x c) 0
      have h6 := mul_le_mul_of_nonneg_left h1 Z.hς.le
      have h7 : D.rest (P i) x ≤ y+Z.ς := by linarith
      have h8 := pow_le_pow_left₀ (D.rest_bounds (P i) hx).1 h7 2
      nlinarith [mul_nonneg Z.hς.le (sq_nonneg (y-1)),mul_nonneg Z.hς.le (sub_nonneg.mpr Z.hς1)]
    have := mul_le_mul_of_nonneg_right h3 h2
    linarith
  M_top x hx c := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg _)
    obtain ⟨h1,h2⟩ := D.rest_bounds (P i) hx
    exact mul_le_of_le_one_left (Tune.lo_nonneg (P i) c) (pow_le_one₀ h1 h2)
  top_le c := by
    rw [mul_div_assoc',mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => (Tune.facts (P i) c).2.2.2.2.2.1)
      (Nat.cast_nonneg _)
  top_sum := by
    have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
    rw [← sum_div,sum_comm,div_le_iff₀ hN']
    have h1 (i : Fin N) : ∑ c, Z.lo S (P i) c ≤ 2*(4*D.deepL Z.ρ (2*Z.q)) := by
      refine (sum_le_sum fun c _ => (Tune.facts (Z:=Z) (S:=S) (P i) c).2.2.1).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Tune.co_sum (P i)) two_pos.le
    refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  C_sum x hx := by
    have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
    rw [← sum_div,sum_comm,div_le_iff₀ hN']
    have h1 (i : Fin N) : ∑ c, D.rest (P i) x^2*Z.co S (P i) c ≤ 4*D.deepL Z.ρ (2*Z.q) := by
      refine (sum_le_sum fun c _ => ?_).trans (Tune.co_sum (Z:=Z) (S:=S) (P i))
      obtain ⟨h1,h2⟩ := D.rest_bounds (P i) hx
      exact mul_le_of_le_one_left (Tune.facts (P i) c).2.2.2.2.1 (pow_le_one₀ h1 h2)
    refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  g_sum := by
    have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
    rw [← sum_div,sum_comm,div_le_iff₀ hN']
    have h1 (i : Fin N) : ∑ c, Z.sz S (P i) c ≤
        ((2*Z.q:ℕ):ℝ)^2/((D.n:ℝ)+1)*(4*D.deepL Z.ρ (2*Z.q)) := by
      refine (sum_le_sum fun c _ => (Tune.facts (Z:=Z) (S:=S) (P i) c).2.2.2.2.2.2).trans ?_
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (Tune.co_sum (P i)) (by positivity)
    refine (sum_le_sum fun i _ => h1 i).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
  value x hx := by
    have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
    have h1 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin N))) =>
      ballot_value (Z:=Z) (S:=S) (P i) hx
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at h1
    have e1 : ∑ c, x c*((∑ i, sampleCharge D.h (P i) x c)/N) =
        (∑ i, ∑ c, x c*sampleCharge D.h (P i) x c)/N := by
      rw [sum_comm,sum_div]
      exact sum_congr rfl fun c _ => by rw [← mul_sum]; ring
    have e2 : ∑ c, (∑ i, D.rest (P i) x^2*Z.co S (P i) c)/N =
        (∑ i, ∑ c, D.rest (P i) x^2*Z.co S (P i) c)/N := by rw [sum_comm,sum_div]
    rw [e1,e2,mul_div_assoc',mul_div_assoc',← add_div,div_le_iff₀ hN']
    linarith
  a_convex c := mean_convex cone_convex fun i => head_convex (P i) c
  part_convex δ hδ c := by
    have h1 (i : Fin N) : ConvexOn ℝ {x : Fin m → ℝ | ∀ i, 0 ≤ x i} fun x =>
        max (D.rest (P i) x-Z.ς*x c) 0^2/(8*(x c+δ))*Z.lo S (P i) c :=
      scale_convex (ratio_convex (g:=fun x => 8*(x c+δ)) (gap_convex (P i) Z.hς.le c)
        (fun x _ => le_max_right _ _) (fun x hx => by have := hx c; positivity)
        fun x y a b hab => by
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          linear_combination (-8*δ)*hab) (Tune.lo_nonneg (P i) c)
    refine (mean_convex cone_convex h1).congr fun x _ => ?_
    dsimp only
    rw [sum_div,sum_div,sum_div]
    exact sum_congr rfl fun i _ => by ring
  C_convex c := by
    have h1 (i : Fin N) : ConvexOn ℝ {x : Fin m → ℝ | ∀ i, 0 ≤ x i} fun x =>
        D.rest (P i) x^2*(Z.co S (P i) c-Z.lo S (P i) c/2) :=
      scale_convex (square_convex (rest_convex (P i)) fun x hx => (D.rest_bounds (P i) hx).1)
        (by linarith [(Tune.facts (Z:=Z) (S:=S) (P i) c).2.2.1])
    refine (mean_convex cone_convex h1).congr fun x _ => ?_
    dsimp only
    rw [div_right_comm,← sub_div]
    refine congrArg (· / (N:ℝ)) ?_
    rw [sum_div,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring

#print axioms JointRanks.Degree.Plan.law_draws
#print axioms JointRanks.Degree.Plan.deepField
end Degree.Plan
end JointRanks
