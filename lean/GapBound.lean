import GapElection

/-! A lower bound for every rule on the copied elections. The name of a copy at
rank J may carry too much weight when its bit is off, as long as it carries
correspondingly less when the bit is on. -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real JointRanks.Reading
variable {r G f m T : ℕ} {Ω : Type} [Fintype Ω] {own : Fin r → Ω → Bool} {ℓ : Fin r → ℕ}
  {p : Bool → Ω → ℝ} {X : Bool → Fin r → ℝ} {Y : Fin r → ℝ}
  {limit : Asked T m → Prop} {e : Name (sizes G ℓ) f ≃ Fin m}

/-- Allowed excess at rank J by the state of the bit. -/
def tilt (μ θ : ℝ) (b : Bool) : ℝ := if b then -μ else μ*(1-θ)

def bump (J : Fin r) (μ θ : ℝ) (ξ : Fin G → Bool) : Name (sizes G ℓ) f → ℝ
  | .inl a => if a.1 = J then Fin.addCases (fun g => tilt μ θ (ξ g)) (fun _ => 0) a.2 else 0
  | .inr _ => 0

def chance (e : Name (sizes G ℓ) f ≃ Fin m) (own : Fin r → Ω → Bool) (p : Bool → Ω → ℝ)
    (ρ : Rule T m limit) (ξ : Fin G → Bool) (c : Name (sizes G ℓ) f) : ℝ :=
  elects e (member own) (law p ξ) ρ c

section
variable (hG : 0 < G) (hℓ : ∀ i, 0 < ℓ i) (hp : ∀ b ω, 0 ≤ p b ω)
  (hm : ∀ ω, p false ω ≤ p true ω) (h1 : 1 ≤ mass p false)

include hG hp hm h1 in
theorem chance_nonneg (ρ : Rule T m limit) (ξ : Fin G → Bool) (c : Name (sizes G ℓ) f) :
    0 ≤ chance e own p ρ ξ c :=
  elects_nonneg (law_nonneg hp (by linarith [scale_ge hG hm h1 ξ])) ρ c

include hG hℓ hm h1 in
theorem chance_total (ρ : Rule T m limit) (ξ : Fin G → Bool) :
    ∑ c, chance e own p ρ ξ c = 1 :=
  elects_total (law_total hG hℓ (by linarith [scale_ge hG hm h1 ξ])) ρ

include hG hp hm h1 in
/-- With T draws, setting a bit keeps most of the chance of every name. -/
theorem chance_flip (ρ : Rule T m limit) {θ : ℝ} (hg1 : mass p true - mass p false ≤ G)
    (hθ : T*((mass p true - mass p false)/G) ≤ θ) {ξ : Fin G → Bool} {g : Fin G}
    (hg : ξ g = false) (c : Name (sizes G ℓ) f) :
    (1-θ) * chance e own p ρ ξ c ≤ chance e own p ρ (Function.update ξ g true) c := by
  have hG' : (0:ℝ) < G := Nat.cast_pos.mpr hG
  have hZ := scale_ge hG hm h1 ξ
  have h2 : mass p false ≤ mass p true := sum_le_sum fun ω _ => hm ω
  have hl := fun v => law_flip (ℓ:=ℓ) hG hp hm h1 hg v
  have hn := fun v => law_nonneg (ℓ:=ℓ) hp (by linarith : 0 < scale p ξ) v
  set d := (mass p true - mass p false)/G with hd
  have hd1 : d ≤ 1 := div_le_one_of_le₀ hg1 hG'.le
  have hb : 1-θ ≤ (1-d)^T := by
    have := one_add_mul_le_pow (a:=-d) (by linarith) T
    rw [← sub_eq_add_neg] at this
    linarith
  unfold chance elects sampled
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ ((ρ.output_lottery _).1 _)
  calc _ ≤ (1-d)^T * ∏ j, law p ξ (x j) :=
        mul_le_mul_of_nonneg_right hb (prod_nonneg fun j _ => hn _)
    _ = ∏ j, (1-d) * law p ξ (x j) := by rw [prod_mul_distrib]; simp
    _ ≤ _ := prod_le_prod (fun j _ => mul_nonneg (by linarith) (hn _)) fun j _ => hl _

theorem bump_sum (J : Fin r) (μ θ : ℝ) (ξ : Fin G → Bool) (Q : Name (sizes G ℓ) f → ℝ) :
    ∑ c, Q c * bump J μ θ ξ c = ∑ g, Q (.inl ⟨J,Fin.castAdd (ℓ J) g⟩) * tilt μ θ (ξ g) := by
  rw [Fintype.sum_sum_type]
  simp only [bump,mul_zero,sum_const_zero,add_zero]
  rw [Fintype.sum_sigma,sum_eq_single J]
  · simp only [if_true]
    rw [Fin.sum_univ_add]
    simp
  · intro i _ hi
    simp [hi]
  · simp

include hG hp hm h1 in
theorem bump_mean (ρ : Rule T m limit) {μ θ : ℝ} (hμ : 0 ≤ μ)
    (hg1 : mass p true - mass p false ≤ G)
    (hθ : T*((mass p true - mass p false)/G) ≤ θ) (J : Fin r) :
    coins (fun ξ => ∑ c, chance e own p ρ ξ c * bump J μ θ ξ c) ≤ 0 := by
  simp only [bump_sum]
  unfold coins
  rw [sampled_sum]
  refine sum_nonpos fun g _ => ?_
  let Q (ξ : Fin G → Bool) : ℝ := μ * chance e own p ρ ξ (.inl ⟨J,Fin.castAdd (ℓ J) g⟩)
  have h := coins_flip g Q
  have h3 : coins (fun ξ => chance e own p ρ ξ (.inl ⟨J,Fin.castAdd (ℓ J) g⟩) * tilt μ θ (ξ g)) ≤
      coins fun ξ => (if ξ g then 0 else Q (Function.update ξ g true)) +
        (-1) * (if ξ g then Q ξ else 0) := by
    refine coins_mono fun ξ => ?_
    cases hg : ξ g
    · have := mul_le_mul_of_nonneg_left (chance_flip (e:=e) (own:=own) hG hp hm h1 ρ hg1 hθ hg
        (.inl ⟨J,Fin.castAdd (ℓ J) g⟩)) hμ
      simp only [tilt,Q]
      simp only [Bool.false_eq_true,if_false,mul_zero,add_zero]
      linarith
    · simp only [tilt,Q,if_true]
      linarith
  refine h3.trans (le_of_eq ?_)
  unfold coins at h ⊢
  rw [sampled_add,sampled_mul,h]
  ring

include hG hℓ hp hm h1 in
theorem column_member (hX : ∀ b i, 0 ≤ X b i) (hY : ∀ i, 0 ≤ Y i) {J : Fin r} {μ θ u h : ℝ}
    (hd : ∀ b i, (∑ ω, if own i ω then p b ω * (path X Y own b i ω + h) else 0) ≤
      u + if i = J then tilt μ θ b else 0)
    (hl : ∀ i, G * mix (fun b => ∑ ω, if own i ω then 0 else p b ω * (path X Y own b i ω + h)) ≤
      u * ℓ i)
    (hf : G * mix (mass p) * (G * mix (fun b => ∑ i, X b i) + ∑ i, ℓ i * Y i) ≤ u * ((r+f:ℕ):ℝ))
    (hh : ∀ ξ : Fin G → Bool, (G * mean (fun b => ∑ i, X b i) ξ + ∑ i, ℓ i * Y i)/((r+f:ℕ):ℝ) ≤ h)
    (hr : 0 < r+f) (hu : 0 ≤ u) (ξ : Fin G → Bool) (c : Name (sizes G ℓ) f) :
    ∑ v, law p ξ v * column (rivals X Y ξ) (member own v) c ≤
      (u * (1+3*sway ξ) + bump J μ θ ξ c)/(G * scale p ξ) := by
  have hG' : (0:ℝ) < G := Nat.cast_pos.mpr hG
  have hZ : 0 < scale p ξ := by linarith [scale_ge hG hm h1 ξ]
  have hln := fun v => law_nonneg (ℓ:=ℓ) hp hZ v
  have hs0 := sway_nonneg ξ
  have hs1 := sway_le_one ξ
  have hR := rivals_nonneg (ℓ:=ℓ) hX hY ξ
  have hus : u ≤ u * (1+3*sway ξ) := le_mul_of_one_le_right hu (by linarith)
  have hM := rivals_total (X:=X) (Y:=Y) (ℓ:=ℓ) hG ξ
  have hh' := hh ξ
  rw [← hM] at hh'
  have hP0 : 0 ≤ h := le_trans (div_nonneg (sum_nonneg fun a _ => hR a) (Nat.cast_nonneg _)) hh'
  rcases c with ⟨i,c⟩ | c
  · refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ((column_group hR (member own v) i c).trans
      (?_ : _ ≤ if member own v i = c then path X Y own (ξ v.2.1) i v.1 + h else 0)) (hln v)).trans ?_
    · split
      · rw [along_member]; linarith
      · exact le_rfl
    refine Fin.addCases (fun g => ?_) (fun a => ?_) c
    · have h3 (v : Atom Ω G ℓ) : (if member own v i = Fin.castAdd (ℓ i) g then
          path X Y own (ξ v.2.1) i v.1 + h else 0) =
          if v.2.1 = g then (if own i v.1 then path X Y own (ξ v.2.1) i v.1 + h else 0) else 0 := by
        unfold member
        by_cases ho : own i v.1
        · simp [ho]
        · have : Fin.natAdd G (v.2.2 i) ≠ Fin.castAdd (ℓ i) g := fun h => by
            have := congrArg Fin.val h
            simp at this
            omega
          simp [ho,this]
      simp only [h3]
      rw [law_plain hℓ ξ fun ω g' => if g' = g then
        (if own i ω then path X Y own (ξ g') i ω + h else 0) else 0]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [sum_eq_single g]
      · simp only [if_true,mul_ite,mul_zero]
        refine (hd (ξ g) i).trans (add_le_add hus (le_of_eq ?_))
        simp [bump]
      · intro g' _ hg'
        simp [hg']
      · simp
    · have h3 (v : Atom Ω G ℓ) : (if member own v i = Fin.natAdd G a then
          path X Y own (ξ v.2.1) i v.1 + h else 0) =
          if v.2.2 i = a then (if own i v.1 then 0 else path X Y own (ξ v.2.1) i v.1 + h) else 0 := by
        unfold member
        by_cases ho : own i v.1
        · have : Fin.castAdd (ℓ i) v.2.1 ≠ Fin.natAdd G a := fun h => by
            have := congrArg Fin.val h
            simp at this
            omega
          simp [ho,this]
        · simp [ho]
      simp only [h3]
      rw [law_left hℓ ξ (fun ω g' => if own i ω then 0 else path X Y own (ξ g') i ω + h) i a]
      have hi : (0:ℝ) < ℓ i := Nat.cast_pos.mpr (hℓ i)
      have hb : bump (f:=f) J μ θ ξ (.inl ⟨i,Fin.natAdd G a⟩ : Name (sizes G ℓ) f) = 0 := by simp [bump]
      rw [hb,add_zero,div_right_comm]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [div_le_iff₀ hi]
      let φ (b : Bool) : ℝ := ∑ ω, if own i ω then 0 else p b ω * (path X Y own b i ω + h)
      have hφ (b) : 0 ≤ φ b := sum_nonneg fun ω _ => by
        split
        · exact le_rfl
        · exact mul_nonneg (hp _ _) (add_nonneg (path_nonneg hX hY _ _ _) hP0)
      have h4 : ∑ g, ∑ ω, p (ξ g) ω * (if own i ω then 0 else path X Y own (ξ g) i ω + h) =
          G * mean φ ξ := by
        unfold mean
        rw [mul_div_cancel₀ _ hG'.ne']
        exact sum_congr rfl fun g _ => sum_congr rfl fun ω _ => by split <;> simp
      rw [h4]
      have h5 := hl i
      calc (G:ℝ) * mean φ ξ ≤ G * ((1+sway ξ) * mix φ) :=
            mul_le_mul_of_nonneg_left (mean_upper hφ hG ξ) hG'.le
        _ = (1+sway ξ) * (G * mix φ) := by ring
        _ ≤ (1+sway ξ) * (u * ℓ i) := mul_le_mul_of_nonneg_left h5 (by linarith)
        _ ≤ (1+3*sway ξ) * (u * ℓ i) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
  · refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (column_filler hR (member own v) c)
      (hln v)).trans ?_
    rw [← sum_mul,law_total hG hℓ hZ,one_mul,hM]
    have hr' : (0:ℝ) < ((r+f:ℕ):ℝ) := Nat.cast_pos.mpr hr
    change _ ≤ (u * (1+3*sway ξ) + 0)/_
    rw [add_zero,div_le_div_iff₀ hr' (by positivity)]
    have hXs (b) : 0 ≤ ∑ i, X b i := sum_nonneg fun i _ => hX b i
    have hYs : 0 ≤ ∑ i, (ℓ i:ℝ) * Y i := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hY i)
    have hPs (b) : 0 ≤ mass p b := sum_nonneg fun ω _ => hp b ω
    have a1 : scale p ξ ≤ (1+sway ξ) * mix (mass p) := mean_upper hPs hG ξ
    have a2 := mean_upper hXs hG ξ
    have hmX : 0 ≤ mix fun b => ∑ i, X b i := by unfold mix; linarith [hXs true,hXs false]
    have hmP : 0 ≤ mix (mass p) := by unfold mix; linarith [hPs true,hPs false]
    have a3 : G * mean (fun b => ∑ i, X b i) ξ + ∑ i, ℓ i * Y i ≤
        (1+sway ξ) * (G * mix (fun b => ∑ i, X b i) + ∑ i, ℓ i * Y i) := by
      have := mul_le_mul_of_nonneg_left a2 hG'.le
      nlinarith [mul_nonneg hs0 hYs]
    have hs2 : (1+sway ξ)*(1+sway ξ) ≤ 1+3*sway ξ := by nlinarith
    set S := G * mix (fun b => ∑ i, X b i) + ∑ i, ℓ i * Y i
    have hS : 0 ≤ S := add_nonneg (mul_nonneg hG'.le hmX) hYs
    calc _ ≤ ((1+sway ξ) * S) * (G * ((1+sway ξ) * mix (mass p))) :=
          mul_le_mul a3 (mul_le_mul_of_nonneg_left a1 hG'.le) (by positivity) (by positivity)
      _ = ((1+sway ξ)*(1+sway ξ)) * (G * mix (mass p) * S) := by ring
      _ ≤ (1+3*sway ξ) * (u * ((r+f:ℕ):ℝ)) := mul_le_mul hs2 hf (by positivity) (by linarith)
      _ = _ := by ring

/-- The finite form of the lower bound. -/
theorem gap_finite (hG : 0 < G) (hℓ : ∀ i, 0 < ℓ i) (hp : ∀ b ω, 0 ≤ p b ω)
    (hm : ∀ ω, p false ω ≤ p true ω) (h1 : 1 ≤ mass p false)
    (hq : ∀ b ω, ∃ q : ℚ, (q:ℝ) = p b ω) (hX : ∀ b i, 0 ≤ X b i) (hY : ∀ i, 0 ≤ Y i)
    {J : Fin r} {μ θ u h : ℝ} (hμ : 0 ≤ μ) (hu : 0 < u)
    (hg1 : mass p true - mass p false ≤ G) (hθ : T*((mass p true - mass p false)/G) ≤ θ)
    (hd : ∀ b i, (∑ ω, if own i ω then p b ω * (path X Y own b i ω + h) else 0) ≤
      u + if i = J then tilt μ θ b else 0)
    (hl : ∀ i, G * mix (fun b => ∑ ω, if own i ω then 0 else p b ω * (path X Y own b i ω + h)) ≤
      u * ℓ i)
    (hf : G * mix (mass p) * (G * mix (fun b => ∑ i, X b i) + ∑ i, ℓ i * Y i) ≤ u * ((r+f:ℕ):ℝ))
    (hh : ∀ ξ : Fin G → Bool, (G * mean (fun b => ∑ i, X b i) ξ + ∑ i, ℓ i * Y i)/((r+f:ℕ):ℝ) ≤ h)
    (hf0 : 0 < f) (e : Name (sizes G ℓ) f ≃ Fin m) (h0 : limit fun _ => ∅) :
    G * ((1-1/√G) * mix fun b => ∑ ω, p b ω * path X Y own b 0 ω) ≤
      distortion T m limit * (u * (1+3/√G)) := by
  classical
  have hG' : (0:ℝ) < G := Nat.cast_pos.mpr hG
  have hZ (ξ : Fin G → Bool) : 0 < scale p ξ := by linarith [scale_ge hG hm h1 ξ]
  have hm0 : 0 < m := by
    have : 0 < Fintype.card (Name (sizes G ℓ) f) := Fintype.card_pos_iff.mpr ⟨.inr ⟨0,hf0⟩⟩
    rwa [Fintype.card_congr e,Fintype.card_fin] at this
  obtain ⟨n,hn,hr⟩ := realize (w:=fun (ξ : Fin G → Bool) (v : Atom Ω G ℓ) => law p ξ v)
    (fun ξ v => law_nonneg hp (hZ ξ) v) (fun ξ => law_total hG hℓ (hZ ξ)) fun ξ v => by
      choose q hq using hq
      refine ⟨q (ξ v.2.1) v.1/((G:ℚ) * (Fintype.card (∀ i, Fin (ℓ i)):ℚ))/
        ((∑ g, ∑ ω, q (ξ g) ω)/(G:ℚ)),?_⟩
      push_cast
      simp only [hq]
      rfl
  have hB : 0 < u * (1+3/√G) := by positivity
  rw [← div_le_iff₀ hB]
  refine le_distortion hm0 h0 hn fun ρ F hF hρ => ?_
  rw [div_le_iff₀ hB]
  let φ (b : Bool) : ℝ := ∑ ω, p b ω * path X Y own b 0 ω
  have hφ (b) : 0 ≤ φ b := sum_nonneg fun ω _ => mul_nonneg (hp _ _) (path_nonneg hX hY _ _ _)
  have hmφ : 0 ≤ mix φ := by unfold mix; linarith [hφ true,hφ false]
  have key (ξ : Fin G → Bool) : G * ((1-sway ξ) * mix φ) ≤ F * (u * (1+3*sway ξ) +
      ∑ c, chance e own p ρ ξ c * bump J μ θ ξ c) := by
    obtain ⟨β,hβ⟩ := hr ξ
    have b1 := law_bound (e:=e) (β:=member own) (x:=rivals X Y ξ) hf0 hβ hρ (rivals_nonneg hX hY ξ)
    simp only [along_member] at b1
    rw [law_plain hℓ ξ fun ω g => path X Y own (ξ g) 0 ω] at b1
    have b2 : ∑ c, elects e (member own) (law p ξ) ρ c *
        ∑ v, law p ξ v * column (rivals X Y ξ) (member own v) c ≤
        (u * (1+3*sway ξ) + ∑ c, chance e own p ρ ξ c * bump J μ θ ξ c)/(G * scale p ξ) := by
      calc _ ≤ ∑ c, chance e own p ρ ξ c * ((u * (1+3*sway ξ) + bump J μ θ ξ c)/(G * scale p ξ)) :=
            sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
              (column_member hG hℓ hp hm h1 hX hY hd hl hf hh (by omega) hu.le ξ c)
              (chance_nonneg hG hp hm h1 ρ ξ c)
        _ = _ := by
            generalize u * (1+3*sway ξ) = w
            simp only [← mul_div_assoc,mul_add]
            rw [← sum_div,sum_add_distrib,← sum_mul,chance_total hG hℓ hm h1,one_mul]
    have b3 := b1.trans (mul_le_mul_of_nonneg_left b2 hF)
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right (mul_pos hG' (hZ ξ))] at b3
    have b4 : ∑ g, ∑ ω, p (ξ g) ω * path X Y own (ξ g) 0 ω = G * mean φ ξ := by
      unfold mean
      rw [mul_div_cancel₀ _ hG'.ne']
    rw [b4] at b3
    exact (mul_le_mul_of_nonneg_left (mean_lower hφ hG ξ) hG'.le).trans b3
  have hs := sway_mean hG
  have hb := bump_mean (e:=e) (own:=own) hG hp hm h1 ρ hμ hg1 hθ J
  have hk := coins_mono key
  have e1 : coins (fun ξ : Fin G → Bool => (G:ℝ) * ((1-sway ξ) * mix φ)) =
      G * mix φ + (-(G * mix φ)) * coins (G:=G) sway := by
    rw [← coins_affine]; exact congrArg _ (funext fun ξ => by ring)
  have e2 : coins (fun ξ : Fin G → Bool => F * (u * (1+3*sway ξ) +
      ∑ c, chance e own p ρ ξ c * bump J μ θ ξ c)) = F * u + (3*F*u) * coins (G:=G) sway +
        F * coins fun ξ : Fin G → Bool => ∑ c, chance e own p ρ ξ c * bump J μ θ ξ c := by
    have e3 : (fun ξ : Fin G → Bool => F * (u * (1+3*sway ξ) +
        ∑ c, chance e own p ρ ξ c * bump J μ θ ξ c)) = fun ξ => (F * u + (3*F*u) * sway ξ) +
          F * ∑ c, chance e own p ρ ξ c * bump J μ θ ξ c := funext fun ξ => by ring
    rw [e3]
    have e4 := coins_affine (G:=G) (F*u) (3*F*u) sway
    unfold coins at e4 ⊢
    rw [sampled_add,sampled_mul,e4]
  rw [e1,e2] at hk
  have c1 := mul_nonpos_of_nonneg_of_nonpos hF hb
  have c2 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 3*F*u)
  have c3 := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ G * mix φ)
  change (G:ℝ) * ((1-1/√G) * mix φ) ≤ _
  calc (G:ℝ) * ((1-1/√G) * mix φ) = G * mix φ - G * mix φ * (1/√G) := by ring
    _ ≤ F * u + 3*F*u * (1/√G) := by linarith
    _ = _ := by ring

end
#print axioms JointRanks.Rankings.gap_finite
end JointRanks.Rankings
