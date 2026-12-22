import ListRare
import ShortLower

/-! The lower bound of Theorem 5, for every d. -/
noncomputable section
namespace JointRanks.Degree
open Finset Filter Real JointRanks.Reading JointRanks.Hide
variable {m T d : ℕ}

/-- The lower bound for order s = v+2g+2 when the errors have a small second moment. -/
theorem rare_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m : ℕ in atTop,
    ∀ T d s v g : ℕ, √(m:ℝ) ≤ T → log T ≤ (1/2+ε/320)*log m → (d:ℝ) ≤ log m → 0 < g →
      s = v+(2*g+2) → v+1 < d → d ≤ v*s → log m*leak d s v g ≤ κ →
      log m*leak d s v g^2*(T*s/√(m*log m)) ≤ κ →
      (1-ε)*(2*√(m*V (log m/(8*(s:ℝ)^2)))) ≤ drawCost m T d := by
  obtain ⟨I,hI1,hI2⟩ := value_family (Λ₀:=ε/8) (δ:=ε/20) (by positivity) (by positivity) (by linarith)
  have hne : I.Nonempty := by
    obtain ⟨xs,h,_⟩ := hI2 (ε/8) le_rfl
    exact ⟨xs,h⟩
  have hE : ∀ xs ∈ I, ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m : ℕ in atTop, ∀ T d s v g : ℕ,
      √(m:ℝ) ≤ T → log T ≤ (1/2+ε/20/16)*log m → 4*(ε/8) ≤ log m/(2*(s:ℝ)^2) → (d:ℝ) ≤ log m →
      0 < g → s = v+(2*g+2) → v+1 < d → d ≤ v*s → log m*leak d s v g ≤ κ →
      log m*leak d s v g^2*(T*s/√(m*log m)) ≤ κ →
      (1-ε/20)^3/(1+5*(ε/20))*
        (2*√(m*max 0 (worthOf xs.get ((1-xs.sum)/2) (log m/(2*(s:ℝ)^2))))) ≤ drawCost m T d := by
    intro xs hxs
    obtain ⟨h1,h2,h3⟩ := list_facts (hI1 xs hxs).1 (hI1 xs hxs).2
    exact list_rare h1 h2 h3 (by positivity) (by positivity) (by linarith)
  choose! κ hκ0 hκ using hE
  refine ⟨I.inf' hne κ,(lt_inf'_iff hne).mpr fun xs hxs => hκ0 xs hxs,?_⟩
  filter_upwards [(eventually_all_finset I).mpr hκ,lower_small hε hε1]
    with m hm hs T d s v g hT hT2 hd hg hsv hv hdv herr herr2
  have hΛ : 0 ≤ log m/(8*(s:ℝ)^2) := by have := log_natCast_nonneg m; positivity
  rcases le_total (log m/(8*(s:ℝ)^2)) (ε/8) with h | h
  · exact hs T d _ hΛ h
  · obtain ⟨xs,hxs,hv'⟩ := hI2 _ h
    have h1 := hm xs hxs T d s v g hT (hT2.trans_eq (by ring)) (by rw [argument_four]; linarith) hd hg
      hsv hv hdv (herr.trans (inf'_le κ hxs)) (herr2.trans (inf'_le κ hxs))
    rw [argument_four,list_worth] at h1
    exact list_step (δ:=ε/20) (by positivity) (by linarith) hε1 hΛ le_rfl hv' h1

/-- The errors and their second moment at an order just above the reach. -/
theorem leak_rare {s v g : ℕ} {u A X l γ κ M : ℝ} (hd : 0 < d) (hγ : 0 < γ) (hX : 1 ≤ X) (hu : 0 < u)
    (hdX : d*X ≤ u^2) (hX2 : 2/γ^2 ≤ X) (hκ : 0 < κ) (hX3 : 4/(γ*κ) ≤ X) (hX4 : 16/(γ^2*κ) ≤ X)
    (hg : γ*u ≤ g) (hsu : u ≤ s) (hM : 0 < M) (hcost : X ≤ cost ((d-1:ℕ):ℝ) v)
    (hl : 0 < l) (hlA : log l ≤ A) (hXA : 2*X = A+log l) (hT : T*√(d:ℝ) = M*exp A) :
    l*leak d s v g ≤ κ ∧ l*leak d s v g^2*(T*s/M) ≤ κ := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hX0 : 0 < X := by linarith
  have hg0 : (0:ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have hs0 : (0:ℝ) < s := hu.trans_le hsu
  have hsd : 0 < √(d:ℝ) := sqrt_pos.mpr hd'
  have hsd2 : √(d:ℝ)*√d = d := mul_self_sqrt hd'.le
  have hg2 : 2*(d:ℝ) ≤ (g:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity)] at hX2
    calc 2*(d:ℝ) ≤ X*γ^2*d := by gcongr
      _ = γ^2*(d*X) := by ring
      _ ≤ γ^2*u^2 := by gcongr
      _ = (γ*u)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hg 2
  have hud : √(d:ℝ) ≤ u := by
    refine sqrt_le_iff.mpr ⟨hu.le,le_trans ?_ hdX⟩
    exact le_mul_of_one_le_right hd'.le hX
  have hT2 : T*s/M = exp A*s/√d := by
    rw [div_eq_div_iff hM.ne' hsd.ne']
    linear_combination (s:ℝ)*hT
  have h2 : leak d s v g ≤ 4*d/(s*g)*exp (-X) := by
    unfold leak
    refine mul_le_mul ?_ (exp_le_exp.mpr (neg_le_neg hcost)) (exp_pos _).le (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : ((d:ℝ)+1)*((g:ℝ)^2+2*d) ≤ (2*d)*(2*(g:ℝ)^2) := by gcongr <;> linarith
    calc _ ≤ (2*d)*(2*(g:ℝ)^2)*(s*g) := by gcongr
      _ = _ := by ring
  have h0 := leak_nonneg d s v g
  have hsg : γ*(d*X) ≤ s*g := by
    calc _ ≤ γ*u^2 := by gcongr
      _ = u*(γ*u) := by ring
      _ ≤ _ := by gcongr
  have h3 : l*exp (-X) ≤ 1 := by
    calc _ = exp (log l)*exp (-X) := by rw [exp_log hl]
      _ = exp (log l-X) := by rw [← exp_add]; rfl
      _ ≤ _ := exp_le_one_iff.mpr (by linarith)
  have h4 : l*exp (-X)^2*exp A = 1 := by
    calc _ = exp (log l)*exp (-X)^2*exp A := by rw [exp_log hl]
      _ = exp (log l+((2:ℕ):ℝ)*(-X)+A) := by rw [exp_add,exp_add,exp_nat_mul]
      _ = 1 := by rw [exp_eq_one_iff]; push_cast; linarith
  constructor
  · calc _ ≤ l*(4*d/(s*g)*exp (-X)) := by gcongr
      _ = 4*d/(s*g)*(l*exp (-X)) := by ring
      _ ≤ 4*d/(s*g)*1 := by gcongr
      _ ≤ κ := by
        rw [mul_one,div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hX3
        calc 4*(d:ℝ) ≤ X*(γ*κ)*d := by gcongr
          _ = κ*(γ*(d*X)) := by ring
          _ ≤ _ := by gcongr
  · rw [hT2]
    have h5 : √(d:ℝ)*(d*X) ≤ u*u^2 := by gcongr
    have h6 : γ^2*(√(d:ℝ)*(d*X)) ≤ s*(g:ℝ)^2 := by
      calc _ ≤ γ^2*(u*u^2) := by gcongr
        _ = u*(γ*u)^2 := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ l*(4*d/(s*g)*exp (-X))^2*(exp A*s/√d) := by gcongr
      _ = 16*(d^2/√d)/(s*g^2)*(l*exp (-X)^2*exp A) := by field_simp; ring
      _ = 16*(√d*d)/(s*g^2) := by
        rw [h4,mul_one]
        congr 2
        rw [div_eq_iff hsd.ne']
        linear_combination -(d:ℝ)*hsd2
      _ ≤ κ := by
        rw [div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ (by positivity)] at hX4
        calc 16*(√(d:ℝ)*d) ≤ X*(γ^2*κ)*(√d*d) := by gcongr
          _ = κ*(γ^2*(√(d:ℝ)*(d*X))) := by ring
          _ ≤ _ := by gcongr

/-- The lower bound when the excess is at least log log m. -/
theorem far_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ A₀ : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ T d : ℕ, 0 < d → 0 < T → A₀ ≤ excess m T d → log (log m) ≤ excess m T d →
      (1-ε)*leading m d (excess m T d+log (log m)) ≤ drawCost m T d := by
  obtain ⟨κ,hκ,hN⟩ := rare_lower (ε:=ε/3) (by positivity) (by linarith)
  obtain ⟨γ,hγd⟩ : ∃ γ, γ = ε/30 := ⟨_,rfl⟩
  have hγ : 0 < γ := by rw [hγd]; positivity
  refine ⟨2*(1+2/γ^2+4/(γ*κ)+16/(γ^2*κ)+(5/γ)^2+3/ε),?_⟩
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hN,exact_lower (ε:=ε/3) (by positivity) (by linarith),
    lower_small (ε:=ε/3) (by positivity) (by linarith),hL.eventually_ge_atTop 1,
    hL.eventually_ge_atTop ((320*(√(1/(ε/12))+1)/(ε/12))^2),eventually_gt_atTop 0]
    with m hN hE hS hl1 hlb hm T d hd hT hA hAl
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  set A := excess m T d with hAd
  set l := log (m:ℝ) with hl
  have hl0 : 0 < l := by linarith
  have hll : 0 ≤ log l := log_nonneg hl1
  obtain ⟨X,hXd⟩ : ∃ X, X = (A+log l)/2 := ⟨_,rfl⟩
  have hXA : 2*X = A+log l := by rw [hXd]; ring
  have p1 : 0 ≤ 2/γ^2 := by positivity
  have p2 : 0 ≤ 4/(γ*κ) := by positivity
  have p3 : 0 ≤ 16/(γ^2*κ) := by positivity
  have p4 : 0 ≤ (5/γ)^2 := by positivity
  have p5 : 0 ≤ 3/ε := by positivity
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hA0 : 0 ≤ A := by linarith
  rw [← hXA]
  set u := reach d (2*X) with hu
  have hu2 : min ((d:ℝ)^2) (d*(2*X)/2) ≤ u^2 := reach_low hd' (by linarith)
  have hu0 : 0 < u := reach_pos hd' (by linarith)
  have hlead : leading m d (2*X) = 2*√(m*V (l/(8*u^2))) := rfl
  rw [hlead]
  have hΛ0 : 0 ≤ l/(8*u^2) := by positivity
  rcases le_or_gt (l/(8*u^2)) (ε/3/8) with h1 | h1
  · refine le_trans ?_ (hS T d _ hΛ0 h1)
    refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rcases le_or_gt (d:ℝ) ((1+γ)*u) with h2 | h2
  · refine value_near hε hε1 (c:=1+γ) (by linarith) (by rw [hγd]; linarith)
      (by positivity) ?_ (hE T d hd)
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := pow_le_pow_left₀ hd'.le h2 2
    calc _ = 8*l*(d:ℝ)^2 := by ring
      _ ≤ 8*l*((1+γ)*u)^2 := by gcongr
      _ = _ := by ring
  · obtain ⟨hdA,hul,hdl,h5u,hAu⟩ := late_facts (ε:=ε/3) hd1 hX1 hγ (by positivity) hu0 hu2
      (by linarith) (by rw [one_div_div]; linarith) h1 h2
    obtain ⟨v,g,s,hg0,hsv,hvd,hdvs,hg1,hs1,hs2,hcost⟩ := order_choice hd hX1 hγ h2 hdA h5u hu0
      fun w hw => le_csSup allowed_bounded hw
    obtain ⟨hTM,hTm,hTle⟩ := draws_form hm hd hT hdl hA0
    have hlog := draws_log (ε:=ε/12) (u:=2*u) hm hT (by positivity) hl hl1 (by linarith)
      (by linarith) (by
        rw [le_div_iff₀ (by positivity)] at hul ⊢
        linarith) hTle (le_sqrt_of_sq_le hlb)
    obtain ⟨k1,k2⟩ := leak_rare (T:=T) (s:=s) (l:=l) hd hγ hX1 hu0 hdA (by linarith) hκ
      (by linarith) (by linarith) hg1 hs1 (sqrt_pos.mpr (by positivity : 0 < (m:ℝ)*l)) hcost hl0
      hAl hXA hTM
    have hfin := hN T d s v g hTm (hlog.trans (by gcongr; linarith)) hdl hg0 hsv hvd hdvs k1 k2
    refine value_near hε hε1 (c:=1+3*γ) (by linarith) (by rw [hγd]; linarith)
      (by positivity) ?_ hfin
    have hs0 : (0:ℝ) < s := hu0.trans_le hs1
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := pow_le_pow_left₀ hs0.le hs2 2
    calc _ = 8*l*(s:ℝ)^2 := by ring
      _ ≤ 8*l*((1+3*γ)*u)^2 := by gcongr
      _ = _ := by ring

/-- Theorem 5, lower bound: S ≥ (1-ε) D(A+min(A,log log m)). -/
theorem sharp_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ A₀ : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ T d : ℕ, 0 < d → 0 < T → A₀ ≤ excess m T d →
      (1-ε)*leading m d (excess m T d+min (excess m T d) (log (log m))) ≤ drawCost m T d := by
  obtain ⟨A₁,h1⟩ := short_lower hε hε1
  obtain ⟨A₂,h2⟩ := far_lower hε hε1
  refine ⟨max A₁ A₂,?_⟩
  filter_upwards [h1,h2] with m h1 h2 T d hd hT hA
  rcases le_total (excess m T d) (log (log m)) with h | h
  · rw [min_eq_left h,← two_mul]
    exact h1 T d hd hT ((le_max_left _ _).trans hA)
  · rw [min_eq_right h]
    exact h2 T d hd hT ((le_max_right _ _).trans hA) h

#print axioms sharp_lower
end JointRanks.Degree
