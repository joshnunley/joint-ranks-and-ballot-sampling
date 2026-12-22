import Tally

/-! The reserve. Independent draws give estimates of the charges of every name. Online
updates find a vector whose charge on each name is close to the target, at a total cost
close to the value of the game. -/
noncomputable section
namespace JointRanks
open Finset Real
variable {Ω A : Type} [Fintype Ω] [Fintype A]

/-- Charges of names, their estimates from one draw, and the facts used about them. -/
structure Field (Ω A : Type) [Fintype Ω] [Fintype A] where
  /-- Law of one draw. -/
  p : Ω → ℝ
  /-- Charge of a name at the first ranks. -/
  first : (A → ℝ) → Ω → A → ℝ
  /-- Weight missing after the first ranks. -/
  rest : (A → ℝ) → Ω → ℝ
  /-- Size of the estimates at the deep ranks. -/
  seen : Ω → A → ℝ
  /-- Estimate of the smaller deep charge. -/
  low : Ω → A → ℝ
  /-- Estimate of the larger deep charge. -/
  high : Ω → A → ℝ
  /-- Means of these quantities, and the budget C for the deep ranks. -/
  a : (A → ℝ) → A → ℝ
  M : (A → ℝ) → A → ℝ
  B : (A → ℝ) → A → ℝ
  C : (A → ℝ) → A → ℝ
  part : (A → ℝ) → A → ℝ
  top : A → ℝ
  g : A → ℝ
  k₁ : ℝ
  k₂ : ℝ
  c₂ : ℝ
  Γ : ℝ
  G₁ : ℝ
  L₁ : ℝ
  U₀ : ℝ
  U₁ : ℝ
  U₂ : ℝ
  V₀ : ℝ
  ς : ℝ
  p_nonneg : ∀ ω, 0 ≤ p ω
  p_sum : ∑ ω, p ω = 1
  cap_pos : 0 < ς
  cap_one : ς ≤ 1
  k₁_nonneg : 0 ≤ k₁
  k₂_nonneg : 0 ≤ k₂
  c₂_nonneg : 0 ≤ c₂
  Γ_nonneg : 0 ≤ Γ
  first_nonneg : ∀ x, (∀ i, 0 ≤ x i) → ∀ ω c, 0 ≤ first x ω c
  first_one : ∀ x, (∀ i, 0 ≤ x i) → ∀ ω c, first x ω c ≤ 1
  first_zero : ∀ x, (∀ i, 0 ≤ x i) → ∀ ω c, 1 ≤ x c → first x ω c = 0
  first_square : ∀ x, (∀ i, 0 ≤ x i) → ∀ ω, ∑ c, first x ω c^2 ≤ 2
  first_sum : ∀ x, (∀ i, 0 ≤ x i) → ∀ ω, ∑ c, first x ω c ≤ U₀
  rest_nonneg : ∀ x, (∀ i, 0 ≤ x i) → ∀ ω, 0 ≤ rest x ω
  rest_one : ∀ x, (∀ i, 0 ≤ x i) → ∀ ω, rest x ω ≤ 1
  seen_nonneg : ∀ ω c, 0 ≤ seen ω c
  seen_le : ∀ ω c, seen ω c ≤ Γ
  seen_sum : ∀ ω, ∑ c, seen ω c ≤ U₁
  seen_card : ∀ ω, ((univ.filter fun c => seen ω c ≠ 0).card : ℝ) ≤ U₂
  low_le : ∀ ω c, |low ω c| ≤ k₁*seen ω c
  high_le : ∀ ω c, |high ω c|+2*|low ω c| ≤ k₂*seen ω c
  a_mean : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, ∑ ω, p ω*first x ω c = a x c
  M_mean : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, ∑ ω, p ω*(rest x ω^2*low ω c) = M x c
  B_mean : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, ∑ ω, p ω*(rest x ω^2*high ω c) = B x c
  part_mean : ∀ x, (∀ i, 0 ≤ x i) → ∀ c,
    ∑ ω, p ω*(max (rest x ω-ς*x c) 0^2*low ω c) = part x c
  g_mean : ∀ c, ∑ ω, p ω*seen ω c = g c
  B_nonneg : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, 0 ≤ B x c
  B_le : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, B x c ≤ 2*M x c
  C_nonneg : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, 0 ≤ C x c
  double : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, M x c^2 ≤ C x c*(2*M x c-B x c)
  part_nonneg : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, 0 ≤ part x c
  part_le : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, part x c ≤ M x c
  part_ge : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, x c ≤ 1 → M x c ≤ (1+ς)*part x c+2*ς*top c
  M_top : ∀ x, (∀ i, 0 ≤ x i) → ∀ c, M x c ≤ top c
  top_le : ∀ c, top c ≤ c₂*g c
  top_sum : ∑ c, top c ≤ 2*L₁
  C_sum : ∀ x, (∀ i, 0 ≤ x i) → ∑ c, C x c ≤ L₁
  g_sum : ∑ c, g c ≤ G₁
  value : ∀ x, (∀ i, 0 ≤ x i) → 2*∑ c, x c*a x c+1/4*∑ c, C x c ≤ V₀
  a_convex : ∀ c, ConvexOn ℝ {x : A → ℝ | ∀ i, 0 ≤ x i} fun x => a x c
  part_convex : ∀ δ, 0 < δ → ∀ c,
    ConvexOn ℝ {x : A → ℝ | ∀ i, 0 ≤ x i} fun x => part x c/(8*(x c+δ))
  C_convex : ∀ c, ConvexOn ℝ {x : A → ℝ | ∀ i, 0 ≤ x i} fun x => C x c-M x c/2

namespace Field
variable (F : Field Ω A) {δ η β : ℝ}

/-- Charge on a name when its reserve is x c. -/
def load (δ : ℝ) (x : A → ℝ) (c : A) : ℝ := 2*F.a x c+F.part x c/(8*(x c+δ))
/-- Estimate of the charge from one draw. -/
def push (δ : ℝ) (x : A → ℝ) (ω : Ω) (c : A) : ℝ :=
  2*F.first x ω c+max (F.rest x ω-F.ς*x c) 0^2*F.low ω c/(8*(x c+δ))
/-- One update of the reserve. -/
def move (δ η β : ℝ) (x : A → ℝ) (ω : Ω) (c : A) : ℝ := max (x c+η*(F.push δ x ω c-β)) 0
/-- Total cost of a reserve together with the deep ranks. -/
def budget (β : ℝ) (x : A → ℝ) : ℝ := β*∑ c, x c+1/4*∑ c, (F.C x c-F.M x c/2)
/-- States that occur. -/
def Good (x : A → ℝ) : Prop := (∀ i, 0 ≤ x i) ∧ ∀ i, x i ≤ 1/F.ς+1

theorem M_nonneg {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) (c : A) : 0 ≤ F.M x c := by
  have := F.B_nonneg x hx c; have := F.B_le x hx c; linarith

theorem a_nonneg {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) (c : A) : 0 ≤ F.a x c := by
  rw [← F.a_mean x hx]
  exact sum_nonneg fun ω _ => mul_nonneg (F.p_nonneg ω) (F.first_nonneg x hx ω c)

theorem g_nonneg (c : A) : 0 ≤ F.g c := by
  rw [← F.g_mean]
  exact sum_nonneg fun ω _ => mul_nonneg (F.p_nonneg ω) (F.seen_nonneg ω c)

theorem M_half {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) (c : A) : F.M x c ≤ 2*F.C x c := by
  have h1 := F.double x hx c
  have h2 := F.B_nonneg x hx c
  have h3 := F.C_nonneg x hx c
  have h4 := F.M_nonneg hx c
  rcases h4.eq_or_lt with h5 | h5
  · linarith
  · refine le_of_mul_le_mul_right ?_ h5
    nlinarith

variable {F}

theorem scale_bounds (hδ : 0 < δ) {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) (ω : Ω) (c : A) :
    0 ≤ max (F.rest x ω-F.ς*x c) 0^2/(8*(x c+δ)) ∧
      max (F.rest x ω-F.ς*x c) 0^2/(8*(x c+δ)) ≤ 1/(8*δ) := by
  have h0 := hx c
  have h1 : max (F.rest x ω-F.ς*x c) 0 ≤ 1 := max_le (by
    have := F.rest_one x hx ω; have := mul_nonneg F.cap_pos.le h0; linarith) zero_le_one
  refine ⟨by positivity,div_le_div₀ zero_le_one (pow_le_one₀ (le_max_right _ _) h1) (by positivity) ?_⟩
  linarith

theorem push_eq (δ : ℝ) (x : A → ℝ) (ω : Ω) (c : A) : F.push δ x ω c =
    2*F.first x ω c+max (F.rest x ω-F.ς*x c) 0^2/(8*(x c+δ))*F.low ω c := by unfold push; ring

theorem push_abs (hδ : 0 < δ) {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) (ω : Ω) (c : A) :
    |F.push δ x ω c| ≤ 2*F.first x ω c+F.k₁/(8*δ)*F.seen ω c := by
  obtain ⟨h0,h1⟩ := scale_bounds (F:=F) hδ hx ω c
  rw [push_eq]
  refine (abs_add_le _ _).trans (add_le_add (abs_of_nonneg
    (mul_nonneg two_pos.le (F.first_nonneg x hx ω c))).le ?_)
  rw [abs_mul,abs_of_nonneg h0]
  calc _ ≤ 1/(8*δ)*(F.k₁*F.seen ω c) := mul_le_mul h1 (F.low_le ω c) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem push_square (hδ : 0 < δ) {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) (ω : Ω) (c : A) :
    F.push δ x ω c^2 ≤ 8*F.first x ω c^2+F.k₁^2*F.Γ/(32*δ^2)*F.seen ω c := by
  have h1 := pow_le_pow_left₀ (abs_nonneg _) (push_abs (F:=F) hδ hx ω c) 2
  rw [sq_abs] at h1
  have h2 := F.seen_nonneg ω c
  have h3 := mul_le_mul_of_nonneg_left (F.seen_le ω c) h2
  have h4 : (F.k₁/(8*δ))^2*(F.seen ω c*F.seen ω c) ≤ (F.k₁/(8*δ))^2*(F.seen ω c*F.Γ) :=
    mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h5 : F.k₁^2*F.Γ/(32*δ^2)*F.seen ω c = 2*((F.k₁/(8*δ))^2*(F.seen ω c*F.Γ)) := by
    field_simp; ring
  rw [h5]
  nlinarith [sq_nonneg (2*F.first x ω c-F.k₁/(8*δ)*F.seen ω c)]

theorem push_mean {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) (c : A) :
    ∑ ω, F.p ω*F.push δ x ω c = F.load δ x c := by
  unfold load
  rw [← F.a_mean x hx,← F.part_mean x hx,mul_sum,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun ω _ => by unfold push; ring

theorem load_nonneg (hδ : 0 < δ) {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) (c : A) : 0 ≤ F.load δ x c := by
  have := hx c
  exact add_nonneg (mul_nonneg two_pos.le (F.a_nonneg hx c))
    (div_nonneg (F.part_nonneg x hx c) (by positivity))

theorem move_good (hδ : 0 < δ) (hη : 0 < η) (hβ : 0 ≤ β)
    (hs : η*(2+F.k₁/(8*δ)*F.Γ) ≤ 1) (x : A → ℝ) (ω : Ω) (h : F.Good x) : F.Good (F.move δ η β x ω) := by
  refine ⟨fun c => le_max_right _ _,fun c => max_le ?_ (by have := F.cap_pos; positivity)⟩
  rcases le_or_gt (1/F.ς) (x c) with h1 | h1
  · have h2 : 1 ≤ x c := le_trans (by rw [one_le_div F.cap_pos]; exact F.cap_one) h1
    have h3 : F.push δ x ω c = 0 := by
      have h4 : max (F.rest x ω-F.ς*x c) 0 = 0 := max_eq_right (by
        have h5 := F.rest_one x h.1 ω
        rw [div_le_iff₀' F.cap_pos] at h1
        linarith)
      unfold push
      rw [F.first_zero x h.1 ω c h2,h4]; simp
    rw [h3]
    have := h.2 c
    have := mul_nonneg hη.le hβ
    linarith
  · have h2 := (le_abs_self _).trans (push_abs (F:=F) hδ h.1 ω c)
    have h3 := F.first_one x h.1 ω c
    have h4 : F.k₁/(8*δ)*F.seen ω c ≤ F.k₁/(8*δ)*F.Γ :=
      mul_le_mul_of_nonneg_left (F.seen_le ω c) (div_nonneg F.k₁_nonneg (by positivity))
    have h5 := mul_le_mul_of_nonneg_left (show F.push δ x ω c-β ≤ 2+F.k₁/(8*δ)*F.Γ by linarith) hη.le
    linarith

variable [Nonempty Ω]

/-- Average of the vectors along the updates. -/
def reserve (F : Field Ω A) (δ η β : ℝ) (N : ℕ) (s : ℕ → Ω) (c : A) : ℝ :=
  tally (F.move δ η β) (fun x _ => x c) N (fun _ => 0) s/N

omit [Nonempty Ω] in
theorem zero_good : F.Good fun _ => 0 := by
  have := F.cap_pos
  exact ⟨fun _ => le_rfl,fun _ => by positivity⟩

variable {N : ℕ}

omit [Nonempty Ω] in
theorem reserve_convex (hN : 0 < N) (s : ℕ → Ω) {f : (A → ℝ) → ℝ}
    (hf : ConvexOn ℝ {x : A → ℝ | ∀ i, 0 ≤ x i} f) :
    (∀ i, 0 ≤ F.reserve δ η β N s i) ∧
      f (F.reserve δ η β N s) ≤ tally (F.move δ η β) (fun x _ => f x) N (fun _ => 0) s/N := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact tally_jensen (step:=F.move δ η β) hf (fun x ω _ c => le_max_right _ _) n
    (x:=fun _ => 0) (fun _ => le_rfl) s

/-- Every name is charged close to the target. -/
theorem reserve_load (hδ : 0 < δ) (hη : 0 < η) (hβ : 0 ≤ β) (hs : η*(2+F.k₁/(8*δ)*F.Γ) ≤ 1)
    (hN : 0 < N) (c : A) :
    draws F.p N (fun s => max (F.load δ (F.reserve δ η β N s) c-β) 0) ≤ (1/F.ς+1)/(η*N)+
      √((4*(β+(1/F.ς+1)/(η*N))+F.k₁^2*F.Γ/(32*δ^2)*F.g c)/N) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hcap := F.cap_pos
  have hstep := fun x ω => move_good (F:=F) hδ hη hβ hs x ω
  set K := 1/F.ς+1 with hK
  set q := F.k₁^2*F.Γ/(32*δ^2)*F.g c with hq
  let st := F.move δ η β
  have hΓ : 0 ≤ F.k₁^2*F.Γ/(32*δ^2) := by
    have : 0 ≤ F.Γ := (F.seen_nonneg (Classical.arbitrary Ω) c).trans (F.seen_le _ c)
    positivity
  have hq0 : 0 ≤ q := mul_nonneg hΓ (F.g_nonneg c)
  have h1 (s : ℕ → Ω) : tally st (fun x ω => F.push δ x ω c-β) N (fun _ => 0) s ≤ K/η := by
    have h2 := tally_pot (step:=st) (h:=fun x ω => F.push δ x ω c-β) (Q:=F.Good) hstep
      (fun x => (K-x c)/η) (fun x hx => div_nonneg (sub_nonneg.mpr (hx.2 c)) hη.le) (fun x ω hx => by
        have h3 : x c+η*(F.push δ x ω c-β) ≤ st x ω c := le_max_left _ _
        have h4 : F.push δ x ω c-β = (η*(F.push δ x ω c-β))/η := by field_simp
        rw [h4,← add_div,div_le_div_iff_of_pos_right hη]
        linarith) N (zero_good (F:=F)) s
    simpa using h2
  let ξ (x : A → ℝ) (ω : Ω) : ℝ := F.load δ x c-F.push δ x ω c
  have h2 (s : ℕ → Ω) : max (F.load δ (F.reserve δ η β N s) c-β) 0 ≤
      K/(η*N)+1/N*|tally st ξ N (fun _ => 0) s| := by
    have hconv : ConvexOn ℝ {x : A → ℝ | ∀ i, 0 ≤ x i} fun x => F.load δ x c := by
      have h3 := ((F.a_convex c).smul (show (0:ℝ) ≤ 2 by norm_num)).add (F.part_convex δ hδ c)
      exact h3
    have h3 := (reserve_convex (F:=F) (δ:=δ) (η:=η) (β:=β) hN s hconv).2
    have h4 := tally_affine (step:=st) ξ (fun x ω => F.push δ x ω c-β) 1 1 β N (fun _ => 0) s
    have h5 : (fun x ω => 1*ξ x ω+1*(F.push δ x ω c-β)+β) = fun x (_ : Ω) => F.load δ x c := by
      funext x ω; simp only [ξ]; ring
    rw [h5] at h4
    change _ ≤ tally st (fun x _ => F.load δ x c) N (fun _ => 0) s/N at h3
    rw [h4] at h3
    have h6 := h1 s
    have h7 := le_abs_self (tally st ξ N (fun _ => 0) s)
    have h8 : (1*tally st ξ N (fun _ => 0) s+1*tally st (fun x ω => F.push δ x ω c-β) N (fun _ => 0) s+
        N*β)/N ≤ (|tally st ξ N (fun _ => 0) s|+K/η+N*β)/N := by gcongr <;> linarith
    have h9 : (|tally st ξ N (fun _ => 0) s|+K/η+N*β)/N =
        K/(η*N)+1/N*|tally st ξ N (fun _ => 0) s|+β := by field_simp; ring
    exact max_le (by linarith) (by positivity)
  have h3 := draws_mono F.p_nonneg N h2
  rw [draws_add F.p_sum,draws_scale] at h3
  refine h3.trans (add_le_add le_rfl ?_)
  have hξ0 (x : A → ℝ) (hx : F.Good x) : ∑ ω, F.p ω*ξ x ω = 0 := by
    simp only [ξ,mul_sub,sum_sub_distrib,← sum_mul,F.p_sum,one_mul]
    rw [push_mean hx.1,sub_self]
  have h4 : draws F.p N (tally st (fun x ω => ξ x ω^2) N fun _ => 0) ≤
      N*(4*(β+K/(η*N))+q) := by
    have h5 := tally_mean_le (step:=st) F.p_nonneg F.p_sum (Q:=F.Good) hstep
      (h:=fun x ω => ξ x ω^2) (h':=fun x ω => 4*(F.push δ x ω c-β)+0*0+(4*β+q))
      (fun x hx => by
        have h6 : ∑ ω, F.p ω*ξ x ω^2 = (∑ ω, F.p ω*F.push δ x ω c^2)-F.load δ x c^2 := by
          have h7 (ω : Ω) : F.p ω*ξ x ω^2 = F.p ω*F.push δ x ω c^2-
              2*F.load δ x c*(F.p ω*F.push δ x ω c)+F.load δ x c^2*F.p ω := by simp only [ξ]; ring
          simp only [h7,sum_add_distrib,sum_sub_distrib,← mul_sum,F.p_sum,push_mean hx.1]; ring
        have h7 : ∑ ω, F.p ω*F.push δ x ω c^2 ≤ 8*F.a x c+q := by
          rw [← F.a_mean x hx.1,hq,← F.g_mean,mul_sum,mul_sum,← sum_add_distrib]
          refine sum_le_sum fun ω _ => ?_
          have h8 := push_square (F:=F) hδ hx.1 ω c
          have h9 := F.first_nonneg x hx.1 ω c
          have h10 : F.first x ω c^2 ≤ F.first x ω c := by nlinarith [F.first_one x hx.1 ω c]
          have := mul_le_mul_of_nonneg_left (h8.trans (add_le_add
            (mul_le_mul_of_nonneg_left h10 (by norm_num : (0:ℝ) ≤ 8)) le_rfl)) (F.p_nonneg ω)
          linarith
        have h8 : 2*F.a x c ≤ F.load δ x c := by
          have := hx.1 c
          exact le_add_of_nonneg_right (div_nonneg (F.part_nonneg x hx.1 c) (by positivity))
        have h9 : ∑ ω, F.p ω*(4*(F.push δ x ω c-β)+0*0+(4*β+q)) = 4*F.load δ x c+q := by
          have h10 (ω : Ω) : F.p ω*(4*(F.push δ x ω c-β)+0*0+(4*β+q)) =
              4*(F.p ω*F.push δ x ω c)+q*F.p ω := by ring
          simp only [h10,sum_add_distrib,← mul_sum,F.p_sum,push_mean hx.1,mul_one]
        rw [h9,h6]
        have := sq_nonneg (F.load δ x c)
        linarith) N (zero_good (F:=F))
    refine h5.trans ?_
    have h6 : draws F.p N (tally st (fun x ω => 4*(F.push δ x ω c-β)+0*0+(4*β+q)) N fun _ => 0) ≤
        draws F.p N fun _ => 4*(K/η)+N*(4*β+q) := draws_mono F.p_nonneg N fun s => by
      rw [tally_affine (step:=st) (fun x ω => F.push δ x ω c-β) (fun _ _ => 0) 4 0 (4*β+q)]
      have := h1 s
      linarith
    refine h6.trans_eq ?_
    rw [draws_const F.p_sum]
    field_simp; ring
  have h0 : 0 ≤ 4*(β+K/(η*N))+q := by
    have : 0 ≤ K/(η*N) := by positivity
    linarith
  have h5 := tally_abs (step:=st) F.p_nonneg F.p_sum (Q:=F.Good) hstep hξ0 N (zero_good (F:=F))
    (sqrt_nonneg (N*(4*(β+K/(η*N))+q))) (by rw [sq_sqrt (by positivity)]; exact h4)
  refine (mul_le_mul_of_nonneg_left h5 (by positivity)).trans_eq ?_
  have e : (4*(β+K/(η*N))+q)/N = (1/(N:ℝ))^2*(N*(4*(β+K/(η*N))+q)) := by field_simp
  rw [e,sqrt_mul (sq_nonneg (1/(N:ℝ))) (N*(4*(β+K/(η*N))+q)),sqrt_sq (by positivity)]

omit [Nonempty Ω] in
theorem push_total (hδ : 0 < δ) {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) (ω : Ω) :
    ∑ c, |F.push δ x ω c| ≤ 2*F.U₀+F.k₁/(8*δ)*F.U₁ := by
  have h0 : 0 ≤ F.k₁/(8*δ) := div_nonneg F.k₁_nonneg (by positivity)
  refine (sum_le_sum fun c _ => push_abs (F:=F) hδ hx ω c).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (F.first_sum x hx ω) two_pos.le)
    (mul_le_mul_of_nonneg_left (F.seen_sum ω) h0)

omit [Nonempty Ω] in
theorem push_squares (hδ : 0 < δ) {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) :
    ∑ ω, F.p ω*∑ c, (F.push δ x ω c-β)^2 ≤
      2*(16+F.k₁^2*F.Γ/(32*δ^2)*F.G₁+Fintype.card A*β^2) := by
  have hΓ (c : A) (ω : Ω) : 0 ≤ F.k₁^2*F.Γ/(32*δ^2) := by
    have : 0 ≤ F.Γ := (F.seen_nonneg ω c).trans (F.seen_le _ c)
    positivity
  have h1 (ω : Ω) : ∑ c, (F.push δ x ω c-β)^2 ≤
      2*(16+Fintype.card A*β^2)+2*∑ c, F.k₁^2*F.Γ/(32*δ^2)*F.seen ω c := by
    have h2 (c : A) : (F.push δ x ω c-β)^2 ≤ 2*(8*F.first x ω c^2)+
        2*(F.k₁^2*F.Γ/(32*δ^2)*F.seen ω c)+2*β^2 := by
      have := push_square (F:=F) hδ hx ω c
      nlinarith [sq_nonneg (F.push δ x ω c+β)]
    refine (sum_le_sum fun c _ => h2 c).trans ?_
    simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    have := F.first_square x hx ω
    linarith
  refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h1 ω) (F.p_nonneg ω)).trans ?_
  have h3 : ∑ ω, F.p ω*(2*(16+Fintype.card A*β^2)+2*∑ c, F.k₁^2*F.Γ/(32*δ^2)*F.seen ω c) =
      2*(16+Fintype.card A*β^2)+2*∑ c, F.k₁^2*F.Γ/(32*δ^2)*F.g c := by
    simp only [mul_add,sum_add_distrib,← sum_mul,F.p_sum,one_mul]
    congr 1
    simp only [← F.g_mean,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun ω _ => by ring
  rw [h3]
  have h4 : ∑ c, F.k₁^2*F.Γ/(32*δ^2)*F.g c ≤ F.k₁^2*F.Γ/(32*δ^2)*F.G₁ := by
    have := F.Γ_nonneg
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left F.g_sum (by positivity)
  linarith

omit [Nonempty Ω] in
theorem budget_convex : ConvexOn ℝ {x : A → ℝ | ∀ i, 0 ≤ x i} (F.budget β) := by
  have h0 : Convex ℝ {x : A → ℝ | ∀ i, 0 ≤ x i} := by
    intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  refine ⟨h0,fun x hx y hy a b ha hb hab => ?_⟩
  have h1 (c : A) := (F.C_convex c).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h1
  unfold budget
  simp only [smul_eq_mul,Pi.add_apply,Pi.smul_apply,sum_add_distrib,← mul_sum]
  have h2 := sum_le_sum fun c (_ : c ∈ (univ : Finset A)) => h1 c
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h2
  linarith

omit [Nonempty Ω] in
theorem budget_le (hδ : 0 < δ) {x : A → ℝ} (hx : ∀ i, 0 ≤ x i) :
    F.budget β x ≤ F.V₀+∑ c, x c*(β-F.load δ x c) := by
  have h1 := F.value x hx
  have h2 (c : A) : x c*F.load δ x c ≤ 2*(x c*F.a x c)+F.M x c/8 := by
    have h3 := F.part_nonneg x hx c
    have h4 := F.part_le x hx c
    have h5 := hx c
    have h6 : x c*(F.part x c/(8*(x c+δ))) ≤ F.part x c/8 := by
      rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_nonneg h3 hδ.le]
    unfold load
    rw [mul_add]
    linarith
  have h3 := sum_le_sum fun c (_ : c ∈ (univ : Finset A)) => h2 c
  rw [sum_add_distrib,← mul_sum,← sum_div] at h3
  unfold budget
  simp only [mul_sub,sum_sub_distrib,← sum_mul,← sum_div]
  linarith

/-- The total cost of the reserve is close to the value. -/
theorem reserve_budget (hδ : 0 < δ) (hη : 0 < η) (hβ : 0 ≤ β) (hs : η*(2+F.k₁/(8*δ)*F.Γ) ≤ 1)
    (hN : 0 < N) :
    draws F.p N (fun s => max (F.budget β (F.reserve δ η β N s)-F.V₀) 0) ≤
      (1/F.ς+1)*(2*F.U₀+F.k₁/(8*δ)*F.U₁)/√N+
        η*(16+F.k₁^2*F.Γ/(32*δ^2)*F.G₁+Fintype.card A*β^2) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hcap := F.cap_pos
  have hstep := fun x ω => move_good (F:=F) hδ hη hβ hs x ω
  set K := 1/F.ς+1 with hK
  have hK0 : 0 ≤ K := by positivity
  set W := 2*F.U₀+F.k₁/(8*δ)*F.U₁ with hW
  have hW0 : 0 ≤ W := (sum_nonneg fun c _ => abs_nonneg _).trans
    (push_total (F:=F) hδ (x:=fun _ => 0) (fun _ => le_rfl) (Classical.arbitrary Ω))
  set q := 16+F.k₁^2*F.Γ/(32*δ^2)*F.G₁+Fintype.card A*β^2 with hq
  let st := F.move δ η β
  let sq (x : A → ℝ) (ω : Ω) : ℝ := ∑ c, (F.push δ x ω c-β)^2
  let ξ (x : A → ℝ) (ω : Ω) : ℝ := ∑ c, x c*(F.push δ x ω c-F.load δ x c)
  let g (x : A → ℝ) (ω : Ω) : ℝ := ∑ c, x c*(β-F.push δ x ω c)-η/2*sq x ω
  have h1 (s : ℕ → Ω) : tally st g N (fun _ => 0) s ≤ 0 := by
    have h2 := tally_pot (step:=st) (h:=g) (Q:=F.Good) hstep
      (fun x => (∑ c, x c^2)/(2*η)) (fun x _ => by positivity) (fun x ω hx => by
        have h3 (c : A) : st x ω c^2 ≤ (x c+η*(F.push δ x ω c-β))^2 := by
          change max _ 0^2 ≤ _
          rcases le_total (x c+η*(F.push δ x ω c-β)) 0 with h | h
          · rw [max_eq_right h,zero_pow two_ne_zero]; exact sq_nonneg _
          · rw [max_eq_left h]
        have h4 := sum_le_sum fun c (_ : c ∈ (univ : Finset A)) => h3 c
        have h5 : ∑ c, (x c+η*(F.push δ x ω c-β))^2 =
            ∑ c, x c^2-2*η*∑ c, x c*(β-F.push δ x ω c)+η^2*sq x ω := by
          simp only [sq]
          rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
          exact sum_congr rfl fun c _ => by ring
        rw [h5] at h4
        have h6 : (∑ c, st x ω c^2)/(2*η) ≤
            (∑ c, x c^2-2*η*∑ c, x c*(β-F.push δ x ω c)+η^2*sq x ω)/(2*η) := by gcongr
        have h7 : (∑ c, x c^2-2*η*∑ c, x c*(β-F.push δ x ω c)+η^2*sq x ω)/(2*η) =
            (∑ c, x c^2)/(2*η)-g x ω := by simp only [g]; field_simp; ring
        linarith) N (zero_good (F:=F)) s
    simpa using h2
  have h2 (s : ℕ → Ω) : max (F.budget β (F.reserve δ η β N s)-F.V₀) 0 ≤
      1/N*|tally st ξ N (fun _ => 0) s|+η/(2*N)*tally st sq N (fun _ => 0) s := by
    have h3 := (reserve_convex (F:=F) (δ:=δ) (η:=η) (β:=β) hN s (budget_convex (F:=F) (β:=β))).2
    have h4 := tally_le (step:=st) (h:=fun x _ => F.budget β x)
      (h':=fun x ω => 1*g x ω+1*(1*ξ x ω+η/2*sq x ω+0)+F.V₀) (Q:=F.Good) hstep (fun x ω hx => by
        have h5 := budget_le (F:=F) (β:=β) hδ hx.1
        have h6 : ∑ c, x c*(β-F.load δ x c) = ∑ c, x c*(β-F.push δ x ω c)+ξ x ω := by
          simp only [ξ]
          rw [← sum_add_distrib]
          exact sum_congr rfl fun c _ => by ring
        simp only [g]
        linarith) N (zero_good (F:=F)) s
    rw [tally_affine (step:=st) g (fun x ω => 1*ξ x ω+η/2*sq x ω+0) 1 1 F.V₀,
      tally_affine (step:=st) ξ sq 1 (η/2) 0] at h4
    have h5 := h1 s
    have h6 := le_abs_self (tally st ξ N (fun _ => 0) s)
    have h7 : 0 ≤ tally st sq N (fun _ => 0) s := by
      have h8 := tally_le (step:=st) (h:=fun _ _ => 0) (h':=sq) (Q:=F.Good) hstep
        (fun x ω _ => sum_nonneg fun c _ => sq_nonneg _) N (zero_good (F:=F)) s
      rwa [tally_const,mul_zero] at h8
    have h8 : tally st (fun x _ => F.budget β x) N (fun _ => 0) s/N ≤
        (|tally st ξ N (fun _ => 0) s|+η/2*tally st sq N (fun _ => 0) s+N*F.V₀)/N := by
      gcongr; linarith
    have h9 : (|tally st ξ N (fun _ => 0) s|+η/2*tally st sq N (fun _ => 0) s+N*F.V₀)/N =
        1/N*|tally st ξ N (fun _ => 0) s|+η/(2*N)*tally st sq N (fun _ => 0) s+F.V₀ := by
      field_simp
    refine max_le ?_ (add_nonneg (by positivity) (mul_nonneg (by positivity) h7))
    change _ ≤ tally st (fun x _ => F.budget β x) N (fun _ => 0) s/N at h3
    linarith
  have h3 := draws_mono F.p_nonneg N h2
  rw [draws_plus,draws_scale,draws_scale] at h3
  have hξ0 (x : A → ℝ) (hx : F.Good x) : ∑ ω, F.p ω*ξ x ω = 0 := by
    simp only [ξ,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    have h4 (ω : Ω) : F.p ω*(x c*(F.push δ x ω c-F.load δ x c)) =
        x c*(F.p ω*F.push δ x ω c)-x c*F.load δ x c*F.p ω := by ring
    simp only [h4,sum_sub_distrib,← mul_sum,F.p_sum,push_mean hx.1]
    ring
  have h4 : draws F.p N (tally st (fun x ω => ξ x ω^2) N fun _ => 0) ≤ N*(K*W)^2 := by
    have h5 := tally_mean_le (step:=st) F.p_nonneg F.p_sum (Q:=F.Good) hstep
      (h:=fun x ω => ξ x ω^2) (h':=fun _ _ => (K*W)^2) (fun x hx => by
        let Y (ω : Ω) : ℝ := ∑ c, x c*F.push δ x ω c
        have e (ω : Ω) : ξ x ω = Y ω-∑ c, x c*F.load δ x c := by
          simp only [ξ,Y,mul_sub,sum_sub_distrib]
        have e2 : ∑ ω, F.p ω*Y ω = ∑ c, x c*F.load δ x c := by
          have h6 := hξ0 x hx
          simp only [e,mul_sub,sum_sub_distrib,← sum_mul,F.p_sum,one_mul] at h6
          linarith
        have h6 : ∑ ω, F.p ω*ξ x ω^2 = (∑ ω, F.p ω*Y ω^2)-(∑ c, x c*F.load δ x c)^2 := by
          have h7 (ω : Ω) : F.p ω*ξ x ω^2 = F.p ω*Y ω^2-2*(∑ c, x c*F.load δ x c)*(F.p ω*Y ω)+
              (∑ c, x c*F.load δ x c)^2*F.p ω := by rw [e]; ring
          simp only [h7,sum_add_distrib,sum_sub_distrib,← mul_sum,F.p_sum,e2]; ring
        have h7 (ω : Ω) : Y ω^2 ≤ (K*W)^2 := by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          refine (abs_sum_le_sum_abs _ _).trans ?_
          refine le_trans ?_ (mul_le_mul_of_nonneg_left (push_total (F:=F) hδ hx.1 ω) hK0)
          rw [mul_sum]
          refine sum_le_sum fun c _ => ?_
          rw [abs_mul,abs_of_nonneg (hx.1 c)]
          exact mul_le_mul_of_nonneg_right (hx.2 c) (abs_nonneg _)
        rw [h6]
        have h8 := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) =>
          mul_le_mul_of_nonneg_left (h7 ω) (F.p_nonneg ω)
        have := sq_nonneg (∑ c, x c*F.load δ x c)
        linarith) N (zero_good (F:=F))
    refine h5.trans_eq ?_
    have h6 : tally st (fun _ _ => (K*W)^2) N (fun _ => 0) = fun _ => N*(K*W)^2 :=
      funext fun s => tally_const _ _ _ _
    rw [h6,draws_const F.p_sum]
  have h5 := tally_abs (step:=st) F.p_nonneg F.p_sum (Q:=F.Good) hstep hξ0 N (zero_good (F:=F))
    (b:=√N*(K*W)) (by positivity) (by rw [mul_pow,sq_sqrt hN'.le]; exact h4)
  have h6 : draws F.p N (tally st sq N fun _ => 0) ≤ N*(2*q) := by
    have h7 := tally_mean_le (step:=st) F.p_nonneg F.p_sum (Q:=F.Good) hstep
      (h:=sq) (h':=fun _ _ => 2*q) (fun x hx => by
        rw [← sum_mul,F.p_sum,one_mul]
        exact push_squares (F:=F) hδ hx.1) N (zero_good (F:=F))
    refine h7.trans_eq ?_
    have h6 : tally st (fun _ _ => 2*q) N (fun _ => 0) = fun _ => N*(2*q) :=
      funext fun s => tally_const _ _ _ _
    rw [h6,draws_const F.p_sum]
  have h7 : 1/N*(√N*(K*W)) = K*W/√N := by
    have : √(N:ℝ)*√N = N := mul_self_sqrt hN'.le
    field_simp
    rw [pow_two,this]
  have h8 : η/(2*N)*(N*(2*q)) = η*q := by field_simp
  have h9 := mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ 1/N by positivity)
  have h10 := mul_le_mul_of_nonneg_left h6 (show (0:ℝ) ≤ η/(2*N) by positivity)
  linarith

#print axioms JointRanks.Field.reserve_budget
#print axioms JointRanks.Field.reserve_load
end Field
end JointRanks
