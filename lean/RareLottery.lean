import ShiftTree

/-! A lottery that serves every rival except on rare records. The likelihood ratio of a
rival may be large on some records. A bound on its high moment, one ballot at a time,
makes the contribution of these records negligible. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {T m d : ℕ} {Ω : Type} [Fintype Ω]

/-- A moment bound gives a bound with a small remainder. -/
theorem rare_split {x y z ε : ℝ} {p : ℕ} (hε : 0 < ε) (_hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x^(p+1) ≤ y^p*z) : x ≤ (1+ε)*y+((1+ε)^p)⁻¹*z := by
  have h1 : 0 < 1+ε := by linarith
  have h2 : 0 ≤ ((1+ε)^p)⁻¹*z := by positivity
  rcases le_or_gt x ((1+ε)*y) with h3 | h3
  · linarith
  · have hx0 : 0 < x := (by positivity : 0 ≤ (1+ε)*y).trans_lt h3
    have h4 : ((1+ε)*y)^p ≤ x^p := pow_le_pow_left₀ (by positivity) h3.le p
    have h5 : x^p*x ≤ x^p*(((1+ε)^p)⁻¹*z) := by
      calc x^p*x = x^(p+1) := (pow_succ x p).symm
        _ ≤ y^p*z := h
        _ = ((1+ε)*y)^p*(((1+ε)^p)⁻¹*z) := by rw [mul_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h4 h2
    have h6 := le_of_mul_le_mul_left h5 (pow_pos hx0 p)
    have h7 : 0 ≤ (1+ε)*y := by positivity
    linarith

/-- Comparison of the weights of the leaves. -/
theorem leaf_rare {F V M : Entries (Fin m) → ℝ} (hF : ∀ E, 0 ≤ F E) (hV : ∀ E, 0 ≤ V E)
    (hM : ∀ E, 0 ≤ M E) {p : ℕ} {ε a : ℝ} (hε : 0 < ε) (ha : 0 ≤ a)
    (h : ∀ E, (places E).card ≤ d → V E^(p+1) ≤ F E^p*(a*M E)) {t : Tree T m} {R : Asked T m}
    (ht : t.legal (perDraw d) R) {S : History T m} (hS : Inside S R) (c : Fin m) :
    leaf V t S c ≤ (1+ε)*leaf F t S c+((1+ε)^p)⁻¹*a^T*leaf M t S c := by
  induction t generalizing R S with
  | stop q =>
    simp only [leaf]
    have h1 : (∏ j, V (S j))^(p+1) ≤ (∏ j, F (S j))^p*(a^T*∏ j, M (S j)) := by
      rw [← prod_pow,← prod_pow]
      have h2 : a^T*∏ j, M (S j) = ∏ j, (a*M (S j)) := by
        rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      rw [h2,← prod_mul_distrib]
      exact prod_le_prod (fun j _ => pow_nonneg (hV _) _) fun j _ =>
        h _ ((card_le_card (hS j)).trans (ht.1 j))
    have h2 := rare_split hε (prod_nonneg fun j _ => hV _) (prod_nonneg fun j _ => hF _)
      (mul_nonneg (pow_nonneg ha T) (prod_nonneg fun j _ => hM (S j))) h1
    calc _ ≤ ((1+ε)*(∏ j, F (S j))+((1+ε)^p)⁻¹*(a^T*∏ j, M (S j)))*q c :=
          mul_le_mul_of_nonneg_right h2 (ht.2.1 c)
      _ = _ := by ring
  | ask j r t ih =>
    simp only [leaf]
    refine (sum_le_sum fun b _ => ih b (ht b) (inside_grow hS j r b)).trans (le_of_eq ?_)
    rw [sum_add_distrib,← mul_sum,← mul_sum]

/-- One lottery bounds the outcome under every law up to a small remainder. -/
theorem rare_lottery {F : Entries (Fin m) → ℝ} (hF : Falls d F) (B : Ω → Ballot m)
    (ρ : Rule T m (perDraw d)) :
    ∃ q : Fin m → ℝ, (∀ c, 0 ≤ q c) ∧ ∑ c, q c ≤ 1 ∧ ∀ w : Ω → ℝ, (∀ ω, 0 ≤ w ω) →
      ∀ (V M : Entries (Fin m) → ℝ), Falls d V → Falls d M → ∀ (lam ε a : ℝ) (p : ℕ), 0 ≤ lam →
      0 < ε → 0 ≤ a → (∀ E, (places E).card ≤ d → hit w B E ≤ lam * V E) →
      (∀ E, (places E).card ≤ d → V E^(p+1) ≤ F E^p*(a*M E)) →
      ∃ t : Fin m → ℝ, (∀ c, 0 ≤ t c) ∧ ∑ c, t c ≤ 1 ∧
        ∀ c, emitted w ρ B c ≤ lam^T * ((1+ε)*q c+((1+ε)^p)⁻¹*a^T*t c) := by
  have hS : Inside (fun _ => ∅ : History T m) (fun _ => ∅) := fun j => by simp [places]
  have hmass {G : Entries (Fin m) → ℝ} (hG : Falls d G) :
      (∀ c, 0 ≤ ∑ s, ρ.weight s * leaf G (ρ.tree s) (fun _ => ∅) c) ∧
      ∑ c, ∑ s, ρ.weight s * leaf G (ρ.tree s) (fun _ => ∅) c ≤ 1 := by
    refine ⟨fun c => sum_nonneg fun s _ =>
      mul_nonneg (ρ.nonneg s) (leaf_nonneg hG (ρ.legal s) _ c),?_⟩
    rw [sum_comm,← ρ.total]
    refine sum_le_sum fun s _ => ?_
    rw [← mul_sum]
    refine mul_le_of_le_one_right (ρ.nonneg s) ((leaf_total hG (ρ.legal s) hS).trans ?_)
    exact prod_le_one (fun j _ => hG.nonneg _) fun j _ => hG.start
  refine ⟨_,(hmass hF).1,(hmass hF).2,fun w hw V M hV hM lam ε a p hl hε ha hc h => ?_⟩
  refine ⟨_,(hmass hM).1,(hmass hM).2,fun c => ?_⟩
  unfold emitted Rule.output
  rw [sampled_sum,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [sampled_mul]
  have h1 := leaf_bound (T:=T) hV hw hc (ρ.legal s) hS c
  have h2 (x : Fin T → Ω) : fits (fun _ => ∅ : History T m) (fun j => B (x j)) = 1 := by
    unfold fits
    exact prod_eq_one fun j _ => if_pos fun e he => absurd he (notMem_empty e)
  simp only [h2,one_mul] at h1
  have h3 := leaf_rare hF.nonneg hV.nonneg hM.nonneg hε ha h (ρ.legal s) hS c
  calc _ ≤ ρ.weight s * (lam^T * leaf V (ρ.tree s) (fun _ => ∅) c) :=
        mul_le_mul_of_nonneg_left h1 (ρ.nonneg s)
    _ ≤ ρ.weight s * (lam^T * ((1+ε)*leaf F (ρ.tree s) (fun _ => ∅) c+
        ((1+ε)^p)⁻¹*a^T*leaf M (ρ.tree s) (fun _ => ∅) c)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (pow_nonneg hl T))
          (ρ.nonneg s)
    _ = _ := by ring

#print axioms JointRanks.Rare.rare_lottery
end JointRanks.Rare
