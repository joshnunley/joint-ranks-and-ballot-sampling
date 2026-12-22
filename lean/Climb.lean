import SeedRule

/-! The switch at two with random unbiased charges. Each update is a function of
the current vector and one fresh draw. Only the mean cost, the mean squared
norm and an upper bound on single increments enter. -/
noncomputable section
namespace JointRanks
open Finset
variable {Ω A : Type} [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A]
    {p : Ω → ℝ} {Z : (A → ℝ) → Ω → A → ℝ} {η l G H : ℝ} {w : A → ℝ}

/-- Total of the vectors played in t rounds. -/
def climb (Z : (A → ℝ) → Ω → A → ℝ) (η l : ℝ) : ℕ → (A → ℝ) → (ℕ → Ω) → A → ℝ
  | 0, _, _ => fun _ => 0
  | t+1, q, s => fun i => predict 2 l q i +
      climb Z η l t (fun i => q i + η * Z (predict 2 l q) (s 0) i) (fun k => s (k+1)) i

omit [Fintype Ω] [Nonempty Ω] in
theorem climb_mass (hl : 0 < l) (t : ℕ) (q : A → ℝ) (s : ℕ → Ω) :
    (∀ i, 0 ≤ climb Z η l t q s i) ∧ ∑ i, climb Z η l t q s i = t*l := by
  induction t generalizing q s with
  | zero => simp [climb]
  | succ t ih =>
    obtain ⟨hy,hs,_⟩ := selection zero_le_two hl q
    obtain ⟨hn,he⟩ := ih (fun i => q i + η * Z (predict 2 l q) (s 0) i) (fun k => s (k+1))
    refine ⟨fun i => add_nonneg (hy i) (hn i),?_⟩
    simp only [climb,sum_add_distrib]
    rw [he]
    simp only [predict,hs,Nat.cast_add,Nat.cast_one]
    ring

omit [Fintype Ω] [Nonempty Ω] in
theorem climb_congr (t : ℕ) (q : A → ℝ) (s s' : ℕ → Ω)
    (h : ∀ k < t, ∀ y, Z y (s k) = Z y (s' k)) : climb Z η l t q s = climb Z η l t q s' := by
  induction t generalizing q s s' with
  | zero => rfl
  | succ t ih =>
    funext i
    rw [climb,climb,h 0 (Nat.succ_pos t)]
    rw [ih _ (fun k => s (k+1)) (fun k => s' (k+1)) fun k hk y => h (k+1) (by omega) y]

/-- What the charges must satisfy at every vector of mass l. -/
structure Fair (p : Ω → ℝ) (Z : (A → ℝ) → Ω → A → ℝ) (η l G H W : ℝ) (w : A → ℝ) (a : A) : Prop where
  zero : ∀ y : A → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = l → ∀ ω i, 1 ≤ y i → Z y ω i = 0
  small : ∀ y : A → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = l → ∀ ω i, η * Z y ω i ≤ 1
  cost : ∀ y : A → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = l → ∑ ω, p ω * ∑ i, y i * Z y ω i ≤ G
  square : ∀ y : A → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = l → ∑ ω, p ω * ∑ i, (Z y ω i)^2 ≤ H
  gain : ∀ y : A → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = l → W - ∑ i, y i * w i ≤ ∑ ω, p ω * Z y ω a

theorem climb_induction (hl : 0 < l) (hη : 0 < η) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    {W : ℝ} {a : A} (h : Fair p Z η l G H W w a) (t : ℕ) (q : A → ℝ) :
    l*q a + t*(l*η*W - η*G - η^2/2*H) ≤ capital 2 l q + l*2 +
      l*η*draws p t (fun s => ∑ i, climb Z η l t q s i * w i) := by
  induction t generalizing q with
  | zero => simpa [climb,draws] using capital_lower zero_le_two hl q a
  | succ t ih =>
    set y := predict 2 l q with hy
    obtain ⟨hy0,hyl,_⟩ := selection zero_le_two hl q
    change (∀ i, 0 ≤ y i) at hy0
    change ∑ i, y i = l at hyl
    set A₀ := l*η*W - η*G - η^2/2*H with hA
    let q' (ω : Ω) : A → ℝ := fun i => q i + η * Z y ω i
    let F (ω : Ω) := draws p t (fun s => ∑ i, climb Z η l t (q' ω) s i * w i)
    have hx (ω : Ω) : l*q a + l*η*Z y ω a + t*A₀ ≤
        capital 2 l q + η*(∑ i, y i * Z y ω i) + η^2/2*(∑ i, (Z y ω i)^2) + l*2 + l*η*F ω := by
      have h1 := ih (q' ω)
      have hu (i : A) (he : η * Z y ω i ≠ 0) :
          predict 2 l q i < 2 ∧ predict 2 l q i + η*Z y ω i ≤ 2 := by
        have h2 : y i < 1 := lt_of_not_ge fun h2 => he (by rw [h.zero y hy0 hyl ω i h2,mul_zero])
        have h3 := h.small y hy0 hyl ω i
        rw [← hy]
        constructor <;> linarith only [h2,h3]
      have h2 := capital_step zero_le_two hl q (fun i => η * Z y ω i) hu
      have h3 : ∑ i, (predict 2 l q i * (η * Z y ω i) + (η * Z y ω i)^2/2) =
          η*(∑ i, y i * Z y ω i) + η^2/2*(∑ i, (Z y ω i)^2) := by
        rw [mul_sum,mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by rw [← hy]; ring
      rw [h3] at h2
      change l*(q a + η * Z y ω a) + t*A₀ ≤ capital 2 l (q' ω) + l*2 + l*η*F ω at h1
      change capital 2 l (q' ω) ≤ _ at h2
      linarith only [h1,h2]
    have hx' (ω : Ω) : p ω * (l*q a + t*A₀) + l*η*(p ω * Z y ω a) ≤
        p ω * (capital 2 l q + l*2) + η*(p ω * ∑ i, y i * Z y ω i) +
          η^2/2*(p ω * ∑ i, (Z y ω i)^2) + l*η*(p ω * F ω) := by
      linarith only [mul_le_mul_of_nonneg_left (hx ω) (hp ω)]
    have he := sum_le_sum (s:=univ) fun ω _ => hx' ω
    simp only [sum_add_distrib,← sum_mul,← mul_sum,hs,one_mul] at he
    have hc := mul_le_mul_of_nonneg_left (h.cost y hy0 hyl) hη.le
    have hq := mul_le_mul_of_nonneg_left (h.square y hy0 hyl) (by positivity : 0 ≤ η^2/2)
    have hg := mul_le_mul_of_nonneg_left (h.gain y hy0 hyl) (mul_pos hl hη).le
    have hstep : draws p (t+1) (fun s => ∑ i, climb Z η l (t+1) q s i * w i) =
        (∑ i, y i * w i) + ∑ ω, p ω * F ω := by
      rw [draws]
      have h4 (ω : Ω) : draws p t (fun ds => ∑ i, climb Z η l (t+1) q
          (fun i => Nat.casesOn i ω ds) i * w i) = (∑ i, y i * w i) + F ω := by
        change _ = _ + draws p t _
        rw [← draws_add hs]
        congr 1
        funext ds
        simp only [climb,add_mul,sum_add_distrib]
        rfl
      simp only [h4,mul_add,sum_add_distrib,← sum_mul,hs,one_mul]
    rw [hstep]
    push_cast
    linarith only [he,hc,hq,hg,hA]

/-- The average of the vectors played pays for the target. -/
theorem climb_bound (hl : 0 < l) (hη : 0 < η) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    {W : ℝ} {a : A} (h : Fair p Z η l G H W w a) {t : ℕ} (ht : 0 < t) :
    W ≤ draws p t (fun s => ∑ i, climb Z η l t (fun _ => 0) s i * w i)/t +
      ((G+η/2*H)/l + 2/(t*η)) := by
  have h1 := climb_induction hl hη hp hs h t (fun _ => 0)
  have h0 := capital_zero (A:=A) zero_le_two hl
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  set D := draws p t (fun s => ∑ i, climb Z η l t (fun _ => 0) s i * w i)
  refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos ht' hl) hη)
  have e : t*l*η*(D/t+((G+η/2*H)/l+2/(t*η))) = l*η*D + t*(η*G+η^2/2*H) + l*2 := by
    field_simp
    ring
  rw [e]
  simp only [mul_zero,zero_add] at h1
  linarith only [h1,h0]

#print axioms JointRanks.climb_bound
#print axioms JointRanks.climb_mass
end JointRanks
