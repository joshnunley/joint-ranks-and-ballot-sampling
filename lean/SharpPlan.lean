import SharpChoice

/-! The conditions of the sharp cover hold for every large number of candidates. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real JointRanks.Reading JointRanks.Rare Filter

theorem power_room {a x θ : ℝ} (ha : 0 < a) (h : 2/a ≤ exp (θ/50*x)) :
    10000*exp (-(θ*x)) ≤ a^50 := by
  have h1 := pow_le_pow_left₀ (by positivity) h 50
  rw [← exp_nat_mul,show ((50:ℕ):ℝ)*(θ/50*x) = θ*x by push_cast; ring,div_pow,
    div_le_iff₀ (by positivity)] at h1
  have h2 : exp (θ*x)*exp (-(θ*x)) = 1 := by rw [← exp_add]; simp
  have h3 : (2:ℝ)^50*exp (-(θ*x)) ≤ exp (θ*x)*a^50*exp (-(θ*x)) :=
    mul_le_mul_of_nonneg_right h1 (exp_pos _).le
  calc 10000*exp (-(θ*x)) ≤ 2^50*exp (-(θ*x)) := by gcongr; norm_num
    _ ≤ _ := h3
    _ = a^50*(exp (θ*x)*exp (-(θ*x))) := by ring
    _ = _ := by rw [h2,mul_one]

/-- The number of blocks per reading. -/
theorem blocks_few {b l ξ d u v W B A a : ℝ} (hξ : 0 < ξ) (hd : 0 < d) (hu : ξ*d/2 ≤ u) (ha : 0 < a)
    (hW : 0 ≤ W) (hb : b ≤ 3*l/ξ) (hl : l ≤ 8*v^2*W) (hv : v^2 ≤ d*B) (hB : B ≤ 2*A)
    (h : a*(96/ξ^2*A) ≤ 1) (hl0 : 0 ≤ l) : b/u ≤ W/a := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  calc b/u ≤ (3*l/ξ)/(ξ*d/2) := by gcongr
    _ = 6/(ξ^2*d)*l := by field_simp; ring
    _ ≤ 6/(ξ^2*d)*(8*(d*(2*A))*W) := by
      refine mul_le_mul_of_nonneg_left (hl.trans ?_) (by positivity)
      have h1 : v^2 ≤ d*(2*A) := hv.trans (by gcongr)
      gcongr
    _ = 96/ξ^2*A*W := by field_simp; ring
    _ ≤ W/a := by
      rw [le_div_iff₀ ha]
      calc _ = a*(96/ξ^2*A)*W := by ring
        _ ≤ 1*W := by gcongr
        _ = W := one_mul W

/-- The mass is at most five times the number from which A is counted. -/
theorem mass_five {m d v : ℕ} {ξ y : ℝ} (hξ : 0 ≤ ξ) (hξ1 : ξ ≤ 1/8) (hm : 0 < m) (hd : 0 < d)
    (hv : (9:ℝ)/128*d ≤ (v:ℝ)^2) (hy0 : 0 ≤ y) (hy : y ≤ (1+3*ξ)*log m/(8*(v:ℝ)^2)) :
    √((m:ℝ)*(2*V (y/2))) ≤ 5*base m d := by
  have h1 := mass_base hξ hξ1 hm hd hv
  have h2 := base_pos (d:=d) hm
  have h3 : V (y/2) ≤ V ((1+3*ξ)*log m/(8*(v:ℝ)^2)) := value_mono (by linarith)
  have h4 : √(2:ℝ) ≤ 3/2 := by rw [sqrt_le_iff]; norm_num
  calc _ ≤ √(2*((m:ℝ)*V ((1+3*ξ)*log m/(8*(v:ℝ)^2)))) := by
        refine sqrt_le_sqrt ?_
        have : (m:ℝ)*V (y/2) ≤ m*V ((1+3*ξ)*log m/(8*(v:ℝ)^2)) := by gcongr
        linarith
    _ = √2*√((m:ℝ)*V ((1+3*ξ)*log m/(8*(v:ℝ)^2))) := sqrt_mul (by norm_num) _
    _ ≤ 3/2*(3*base m d) := mul_le_mul h4 h1 (sqrt_nonneg _) (by norm_num)
    _ ≤ _ := by linarith

theorem base_upper {m d : ℕ} (hd : 0 < d) (hl : 1 ≤ log (m:ℝ)) : base m d ≤ √(m:ℝ)*log m := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  refine max_le ?_ (le_mul_of_one_le_right (sqrt_nonneg _) hl)
  unfold turning
  rw [sqrt_mul (Nat.cast_nonneg m)]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  refine (sqrt_le_sqrt (div_le_self (by linarith) hd1)).trans ?_
  exact sqrt_le_iff.mpr ⟨by linarith,le_self_pow₀ hl (by norm_num)⟩

/-- The mass is at most three logarithms. -/
theorem width_upper {y l v ξ : ℝ} (hξ : ξ ≤ 1/8) (hl : 1 ≤ l) (hv : 1 ≤ v) (_hy0 : 0 ≤ y)
    (hy : y ≤ (1+3*ξ)*l/(8*v^2)) : 2*V (y/2) ≤ 3*l := by
  have h1 : y ≤ l := by
    refine hy.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h2 : 1 ≤ v^2 := one_le_pow₀ hv
    calc (1+3*ξ)*l ≤ 8*l := by gcongr; linarith
      _ = l*(8*1) := by ring
      _ ≤ _ := by gcongr
  have h2 : V (y/2) ≤ max 1 l := (value_mono (by linarith)).trans value_upper
  rw [max_eq_right hl] at h2
  linarith

/-- The term with G₁. -/
theorem read_small {a A B κ v n d L W : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : B ≤ 2*A) (hd : 0 < d)
    (hv : v^2 ≤ d*B) (hn : d/2 ≤ n) (hL : 0 ≤ L) (hLW : L ≤ W) (h : a*(112*A) ≤ κ) :
    7*a*(v^2/(n+1)*(4*L)) ≤ κ*W := by
  have h1 : v^2/(n+1) ≤ 4*A := by
    rw [div_le_iff₀ (by linarith)]
    calc v^2 ≤ d*(2*A) := hv.trans (by gcongr)
      _ = 4*A*(d/2) := by ring
      _ ≤ 4*A*(n+1) := by gcongr; linarith
  calc _ ≤ 7*a*(4*A*(4*W)) := by gcongr
    _ = a*(112*A)*W := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (hL.trans hLW)

/-- A plan with a tune and all conditions. -/
theorem fine_plan {m T d p q n₀ : ℕ} [NeZero m] (D : Plan m) {ξ κ A B a : ℝ} (hξ : 0 < ξ)
    (hξ1 : ξ ≤ 1/16) (hκ : 0 < κ) (hκ1 : κ ≤ 1/2) (hA : 2 ≤ A) (hBA : A ≤ B) (hB2 : B ≤ 2*A)
    (hBl : B ≤ A+log (log m)) (c1 : D.h+D.u+D.n = d) (hd : (0:ℝ) < d) (c2 : ξ*d/2 ≤ D.u) (c3 : 0 < q)
    (c4 : 2*q ≤ n₀) (c5 : n₀ ≤ D.n) (c6 : (9:ℝ)/128*d ≤ ((2*q:ℕ):ℝ)^2)
    (c7 : ((2*q:ℕ):ℝ) ≤ reach d B) (c8 : 2*cost n₀ ((2*q:ℕ):ℝ) ≤ (1-ξ/2)*B)
    (c9 : 4*cost n₀ q ≤ cost n₀ ((2*q:ℕ):ℝ)) (c10 : 0 ≤ cost n₀ ((2*q:ℕ):ℝ))
    (c11 : (D.n:ℝ)+1 ≤ 2*d) (c12 : (d:ℝ)/2 ≤ D.n) (c13 : ((D.n:ℝ)+1)/((D.n:ℝ)+1-n₀) ≤ 2/ξ)
    (hdL : (d:ℝ) ≤ log m) (hratio : ∀ i < D.b, (D.cut (i+1):ℝ) ≤ (1+2*ξ)*D.cut i)
    (hbL : (D.b:ℝ) ≤ 3*log m/ξ) (hd1 : D.deepL (1+2*ξ) (2*q) ≤ (1+3*ξ)*log m/(8*((2*q:ℕ):ℝ)^2))
    (hd2 : log m/(8*((2*q:ℕ):ℝ)^2) ≤ D.deepL (1+2*ξ) (2*q)) (hc0 : (log (m:ℝ))^10 ≤ D.cut 0)
    (g3 : 4/ξ ≤ log m) (hlam : 1000 ≤ log (m:ℝ)) (hp : (log (m:ℝ))^(p+60) ≤ exp (log m/100))
    (had : a = κ/(divisor ξ*(1+A))) (hal : 1 ≤ a*log m) (hroom : 10000*exp (-(ξ/2*A)) ≤ a^50)
    (hA1 : exp A*log m ≤ (log (m:ℝ))^p) (hTe : (T:ℝ) = base m d*exp A) :
    ∃ Z : D.Tune, Z.q = q ∧ Z.ρ = 1+2*ξ ∧ Fine D Z T d p κ a A (cost n₀ ((2*q:ℕ):ℝ)) (ξ/2)
      (2*V (D.deepL (1+2*ξ) (2*q)/2)) := by
  have hm : 0 < m := NeZero.pos m
  have hA0 : 0 ≤ A := by linarith
  have hl0 : 0 < log (m:ℝ) := by linarith
  have hd0 : 0 < d := Nat.cast_pos.mp hd
  obtain ⟨a0,a1⟩ := divisor_use (ξ:=ξ) hκ hκ1 hA0
  rw [← had] at a0 a1
  obtain ⟨k1,k2,k3⟩ := divisor_large (ξ:=ξ)
  have hR := roof_large ξ
  have hdv : divisor ξ ≤ divisor ξ*(1+A) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hdA : divisor ξ*A ≤ divisor ξ*(1+A) := by gcongr; linarith
  have u1 : a*(72*roof ξ) ≤ κ := a1 _ (by linarith) (k2.trans hdv)
  have u2 : a*(96/ξ^2*A) ≤ κ := a1 _ (by positivity) (le_trans (by gcongr) hdA)
  have u3 : a*(112*A) ≤ κ := a1 _ (by positivity) (le_trans (by gcongr; linarith) hdA)
  have u4 : a*58 ≤ κ := a1 _ (by norm_num) (by linarith)
  have hρ : 0 ≤ 1+2*ξ := by linarith
  have hL0 : 0 ≤ D.deepL (1+2*ξ) (2*q) := D.deepL_nonneg hρ
  have hVg := value_ge (D.deepL (1+2*ξ) (2*q)/2)
  have hLW : D.deepL (1+2*ξ) (2*q) ≤ 2*V (D.deepL (1+2*ξ) (2*q)/2) := by linarith
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr c3
  have hv1 : (1:ℝ) ≤ ((2*q:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*q)
  have hv2 : ((2*q:ℕ):ℝ)^2 ≤ d*B :=
    (pow_le_pow_left₀ (by positivity) c7 2).trans (reach_square hd (by linarith))
  have hlW : log m ≤ 8*((2*q:ℕ):ℝ)^2*(2*V (D.deepL (1+2*ξ) (2*q)/2)) := by
    have h1 := hd2.trans hLW
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have hB0 : 0 ≤ ξ*(B-A) := mul_nonneg hξ.le (by linarith)
  have hab : a^10 ≤ 1 := pow_le_one₀ a0.le (by linarith)
  obtain ⟨f1,f2⟩ := coef_choice c3 c4 c5 c11 hd c6 rfl c9 c13
  have hdn : D.h+D.u+D.n ≤ d := c1.le
  have hqd : ((2*q:ℕ):ℝ) ≤ log m := le_trans (Nat.cast_le.mpr (by omega)) hdL
  have hbase := base_pos (d:=d) hm
  generalize cost n₀ ((2*q:ℕ):ℝ) = E at *
  refine ⟨{ q := q, C₁ := 57*roof ξ*exp (E/4), C₂ := 15*roof ξ*exp E, ρ := 1+2*ξ, ς := a^10,
            hq := c3, hqn := by omega, hC₁ := by positivity, hC₂ := by positivity, hρ := hρ
            hς := by positivity, hς1 := hab, ratio := hratio, coef₁ := f1, coef₂ := f2 },rfl,rfl,?_⟩
  refine
    { hW := rfl, hς := rfl, hlam := hlam, ha := a0, hκ := by linarith, hκ1 := hκ1, hal := hal
      k1 := ?_, k2 := ?_, c2 := ?_, hΓ := ?_, hG := ?_, hE0 := c10, hE := ?_, hθ := by positivity
      hθ1 := by linarith, hA := hroom, hp := hp, hW1 := ?_, hd := hdn
      hdL := (Nat.cast_le.mpr hdn).trans hdL, hb := ?_, hv := hqd, hA1 := ?_, hE2 := ?_, hT := ?_
      hT1 := ?_, hc0 := hc0 }
  · rw [le_div_iff₀ a0]
    calc 57*roof ξ*exp (E/4)/2*a = a*(57/2*roof ξ)*exp (E/4) := by ring
      _ ≤ 1*exp (E/4) := by
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        have : a*(57/2*roof ξ) ≤ a*(72*roof ξ) := by gcongr; norm_num
        linarith
      _ = _ := one_mul _
  · rw [le_div_iff₀ a0]
    have h1 : exp (E/4) ≤ exp E := exp_le_exp.mpr (by linarith)
    calc (15*roof ξ*exp E+57*roof ξ*exp (E/4))*a ≤ (15*roof ξ*exp E+57*roof ξ*exp E)*a := by gcongr
      _ = a*(72*roof ξ)*exp E := by ring
      _ ≤ 1*exp E := mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
      _ = _ := one_mul _
  · have h1 : (D.n:ℝ)/(q:ℝ)^2 ≤ 115 := by
      have c6' : (9:ℝ)/128*d ≤ 4*(q:ℝ)^2 := c6.trans_eq (by push_cast; ring)
      rw [div_le_iff₀ (by positivity)]; linarith
    calc (1+(D.n:ℝ)/(q:ℝ)^2)/2 ≤ 58 := by linarith
      _ ≤ 1/a := by rw [le_div_iff₀ a0]; linarith
  · exact blocks_few hξ hd c2 a0 (hL0.trans hLW) hbL hlW hv2 hB2 (by linarith) hl0.le
  · exact read_small a0 hA0 hB2 hd hv2 c12 hL0 hLW u3
  · have h1 : (1-ξ/2)*B ≤ (1-ξ/2)*(2*A) := mul_le_mul_of_nonneg_left hB2 (by linarith)
    linarith
  · exact width_upper (by linarith) (by linarith) hv1 hL0 hd1
  · have h1 : 3/ξ ≤ log m := le_trans (by gcongr; norm_num) g3
    calc (D.b:ℝ) ≤ 3/ξ*log m := hbL.trans_eq (by ring)
      _ ≤ log m*log m := by gcongr
      _ = _ := by ring
  · refine le_trans ?_ hA1
    exact le_mul_of_one_le_right (exp_pos _).le (by linarith)
  · linarith
  · have h1 := mass_five hξ.le (by linarith) hm hd0 c6 hL0 hd1
    rw [hTe]
    exact (mul_le_mul_of_nonneg_right h1 (exp_pos A).le).trans_eq (mul_assoc _ _ _)
  · rw [hTe]
    calc _ ≤ √(m:ℝ)*log m*exp A :=
          mul_le_mul_of_nonneg_right (base_upper hd0 (by linarith)) (exp_pos _).le
      _ = √(m:ℝ)*(exp A*log m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hA1 (sqrt_nonneg _)

#print axioms JointRanks.Degree.fine_plan
end JointRanks.Degree
