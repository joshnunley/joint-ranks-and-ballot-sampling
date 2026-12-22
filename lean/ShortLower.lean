import HideLists
import ShortOrder

/-! The lower bound D(2A) of Theorem 5. It holds for every d. -/
noncomputable section
namespace JointRanks.Degree
open Finset Filter Real JointRanks.Reading JointRanks.Hide
variable {m T d : ℕ}

/-- The cost of degree v for d-1 positions. -/
theorem cost_drop {v : ℕ} (hv : v < d) : cost (d:ℝ) v ≤ cost ((d-1:ℕ):ℝ) v := by
  have hd : 0 < d := by omega
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  rcases Nat.eq_zero_or_pos (d-1) with h | h
  · have : v = 0 := by omega
    subst this; simp [cost_zero]
  have hn : (0:ℝ) < ((d-1:ℕ):ℝ) := Nat.cast_pos.mpr h
  have hnd : ((d-1:ℕ):ℝ) ≤ d := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hvn : (v:ℝ) ≤ ((d-1:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have hv0 : (0:ℝ) ≤ v := Nat.cast_nonneg _
  rcases hv0.eq_or_lt with h0 | h0
  · rw [← h0,cost_zero,cost_zero]
  have h1 := rate_linear (x:=(v:ℝ)/d) (y:=(v:ℝ)/((d-1:ℕ):ℝ)) (by positivity)
    (div_le_div_of_nonneg_left hv0 hn hnd) ((div_le_one hn).mpr hvn)
  unfold cost
  have h2 : rate ((v:ℝ)/d)*(v/((d-1:ℕ):ℝ))*(d*((d-1:ℕ):ℝ)/v) ≤
      rate ((v:ℝ)/((d-1:ℕ):ℝ))*(v/d)*(d*((d-1:ℕ):ℝ)/v) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  calc _ = rate ((v:ℝ)/d)*(v/((d-1:ℕ):ℝ))*(d*((d-1:ℕ):ℝ)/v) := by field_simp
    _ ≤ _ := h2
    _ = _ := by field_simp

/-- Errors at an order just above the reach. -/
theorem leak_small {s v g : ℕ} {u A γ κ M : ℝ} (hd : 0 < d) (hγ : 0 < γ) (hA : 0 < A) (hu : 0 < u)
    (hdA : d*A ≤ u^2) (hA2 : 2/γ^2 ≤ A) (hAκ : 8/(γ*κ) ≤ √A) (hκ : 0 < κ)
    (hg : γ*u ≤ g) (hsu : u ≤ s) (hM : 0 < M) (hcost : A ≤ cost ((d-1:ℕ):ℝ) v)
    (hA1 : 1 ≤ A) (hT : T*√(d:ℝ) = M*exp A) : leak d s v g*(1+T*s/M) ≤ κ := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hg0 : (0:ℝ) < g := lt_of_lt_of_le (by positivity) hg
  have hs0 : (0:ℝ) < s := hu.trans_le hsu
  have hsd : 0 < √(d:ℝ) := sqrt_pos.mpr hd'
  have hsd2 : √(d:ℝ)*√d = d := mul_self_sqrt hd'.le
  have hg2 : 2*(d:ℝ) ≤ (g:ℝ)^2 := by
    rw [div_le_iff₀ (by positivity)] at hA2
    calc 2*(d:ℝ) ≤ A*γ^2*d := by gcongr
      _ = γ^2*(d*A) := by ring
      _ ≤ γ^2*u^2 := by gcongr
      _ = (γ*u)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hg 2
  have hud : √(d:ℝ) ≤ u := by
    refine sqrt_le_iff.mpr ⟨hu.le,le_trans ?_ hdA⟩
    exact le_mul_of_one_le_right hd'.le hA1
  have hT2 : T*s/M = exp A*s/√d := by
    rw [div_eq_div_iff hM.ne' hsd.ne']
    linear_combination (s:ℝ)*hT
  have h1 : 1+T*s/M ≤ 2*(exp A*s/√d) := by
    rw [hT2]
    have h2 : 1 ≤ exp A*s/√d := by
      rw [le_div_iff₀ hsd,one_mul]
      have := one_le_exp hA.le
      nlinarith
    linarith
  have h2 : leak d s v g ≤ 4*d/(s*g)*exp (-A) := by
    unfold leak
    refine mul_le_mul ?_ (exp_le_exp.mpr (neg_le_neg hcost)) (exp_pos _).le (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : ((d:ℝ)+1)*((g:ℝ)^2+2*d) ≤ (2*d)*(2*(g:ℝ)^2) := by gcongr <;> linarith
    calc _ ≤ (2*d)*(2*(g:ℝ)^2)*(s*g) := by gcongr
      _ = _ := by ring
  have h0 := leak_nonneg d s v g
  calc _ ≤ 4*d/(s*g)*exp (-A)*(2*(exp A*s/√d)) := by
        refine mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = 8*(d/√d)/g*(exp (-A)*exp A) := by field_simp; ring
    _ = 8*√d/g := by
      rw [← exp_add,neg_add_cancel,exp_zero,mul_one]
      congr 2; rw [div_eq_iff hsd.ne']; exact hsd2.symm
    _ ≤ κ := by
      rw [div_le_iff₀ hg0]
      rw [div_le_iff₀ (by positivity)] at hAκ
      have h3 : √(d:ℝ)*√A ≤ u := by
        rw [← sqrt_mul hd'.le]; exact sqrt_le_iff.mpr ⟨hu.le,hdA⟩
      calc 8*√(d:ℝ) ≤ √A*(γ*κ)*√d := by gcongr
        _ = κ*(γ*(√(d:ℝ)*√A)) := by ring
        _ ≤ κ*(γ*u) := by gcongr
        _ ≤ _ := by gcongr

/-- A bound at one argument gives the bound at a nearby argument. -/
theorem value_near {ε c Λ Λ' S : ℝ} {m : ℕ} (hε : 0 < ε) (hε1 : ε < 1) (hc : 1 ≤ c) (hc1 : c ≤ 1+ε/10)
    (hΛ : 0 ≤ Λ') (h : Λ ≤ c^2*Λ') (hS : (1-ε/3)*(2*√(m*V Λ')) ≤ S) :
    (1-ε)*(2*√(m*V Λ)) ≤ S := by
  have hc2 : 1 ≤ c^2 := one_le_pow₀ hc
  have h1 := root_scale (m:=m) (Nat.cast_nonneg _) hc2
    ((by norm_num : (0:ℝ) ≤ 1/4).trans (value_lower hΛ)) ((value_mono h).trans (value_scale hc2))
  have h2 : (1-ε)*c^2 ≤ 1-ε/3 := by
    have h3 : c^2 ≤ (1+ε/10)^2 := pow_le_pow_left₀ (by linarith) hc1 2
    calc _ ≤ (1-ε)*(1+ε/10)^2 := mul_le_mul_of_nonneg_left h3 (by linarith)
      _ ≤ _ := by nlinarith [pow_pos hε 2,pow_pos hε 3]
  have h0 : 0 ≤ √(m*V Λ') := sqrt_nonneg _
  calc _ ≤ (1-ε)*(2*(c^2*√(m*V Λ'))) := by gcongr
    _ = (1-ε)*c^2*(2*√(m*V Λ')) := by ring
    _ ≤ (1-ε/3)*(2*√(m*V Λ')) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ _ := hS

/-- The number of draws is not much larger than √m. -/
theorem draws_log {ε A u l : ℝ} (hm : 0 < m) (hT : 0 < T) (hε : 0 < ε)
    (hl : l = log m) (hl1 : 1 ≤ l) (hAu : A ≤ u) (hu : 0 ≤ u) (hul : u^2 ≤ l/ε)
    (hTA : (T:ℝ) ≤ √(m*l)*exp A) (hbig : 320*(√(1/ε)+1)/ε ≤ √l) :
    log T ≤ (1/2+ε/320)*l := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hl0 : 0 < l := by linarith
  have h1 : log T ≤ (l+log l)/2+A := by
    refine (log_le_log (Nat.cast_pos.mpr hT) hTA).trans_eq ?_
    rw [log_mul (sqrt_pos.mpr (by positivity)).ne' (exp_pos _).ne',log_exp,log_sqrt (by positivity),
      log_mul hm'.ne' hl0.ne',← hl]
  have h2 : log l ≤ 2*√l := by
    have h3 := log_le_sub_one_of_pos (sqrt_pos.mpr hl0)
    rw [log_sqrt hl0.le] at h3; linarith
  have h4 : u ≤ √(1/ε)*√l := by
    rw [← sqrt_mul (by positivity)]
    exact le_sqrt_of_sq_le (hul.trans_eq (by ring))
  have h5 : (√(1/ε)+1)*√l ≤ ε/320*l := by
    rw [div_le_iff₀ hε] at hbig
    have h6 : √l*√l = l := mul_self_sqrt hl0.le
    calc _ ≤ (√l*ε/320)*√l := by gcongr; linarith
      _ = ε/320*(√l*√l) := by ring
      _ = _ := by rw [h6]
  linarith

/-- The choice of the degree and of the taper. -/
theorem order_choice {A γ u : ℝ} (hd : 0 < d) (hA1 : 1 ≤ A) (hγ : 0 < γ) (h2 : (1+γ)*u < d)
    (hdA : d*A ≤ u^2) (h5u : 5 ≤ γ*u) (hu0 : 0 < u) (hbound : ∀ w ∈ allowed d (2*A), w ≤ u) :
    ∃ v g s : ℕ, 0 < g ∧ s = v+(2*g+2) ∧ v+1 < d ∧ d ≤ v*s ∧ γ*u ≤ g ∧ u ≤ s ∧ (s:ℝ) ≤ (1+3*γ)*u ∧
      A ≤ cost ((d-1:ℕ):ℝ) v := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  set v := ⌊u⌋₊+1 with hv
  set g := ⌈γ*u⌉₊ with hg
  set s := v+(2*g+2) with hs
  have hv1 : u < v := by rw [hv]; push_cast; exact Nat.lt_floor_add_one u
  have hv2 : (v:ℝ) ≤ u+1 := by rw [hv]; push_cast; linarith [Nat.floor_le hu0.le]
  have hg1 : γ*u ≤ g := Nat.le_ceil _
  have hg2 : (g:ℝ) ≤ γ*u+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hsr : (s:ℝ) = v+(2*g+2) := by rw [hs]; push_cast; ring
  have hs1 : u ≤ s := by rw [hsr]; linarith [Nat.cast_nonneg (α:=ℝ) g]
  have hvd : v+1 < d := by
    have : ((v+1:ℕ):ℝ) < d := by push_cast; linarith
    exact_mod_cast this
  refine ⟨v,g,s,Nat.ceil_pos.mpr (by positivity),rfl,hvd,?_,hg1,hs1,by rw [hsr]; linarith,?_⟩
  · have : (d:ℝ) ≤ ((v*s:ℕ):ℝ) := by
      push_cast
      calc (d:ℝ) ≤ d*A := le_mul_of_one_le_right hd'.le hA1
        _ ≤ u*u := by linarith
        _ ≤ _ := by gcongr
    exact_mod_cast this
  · refine le_trans ?_ (cost_drop (by omega))
    by_contra hn
    have h3 : (v:ℝ) ∈ allowed d (2*A) := ⟨by positivity,by
      have : (v:ℝ)+1 < d := by exact_mod_cast hvd
      linarith,by linarith⟩
    exact absurd (hbound _ h3) (not_le.mpr hv1)

/-- The number of draws in terms of the excess. -/
theorem draws_form (hm : 0 < m) (hd : 0 < d) (hT : 0 < T) (hdl : (d:ℝ) ≤ log m)
    (hA : 0 ≤ excess m T d) : T*√(d:ℝ) = √(m*log m)*exp (excess m T d) ∧ √(m:ℝ) ≤ T ∧
      (T:ℝ) ≤ √(m*log m)*exp (excess m T d) := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl0 : 0 < log (m:ℝ) := hd'.trans_le hdl
  have h1 : √(m:ℝ) ≤ √(m*(log m/d)) :=
    sqrt_le_sqrt (le_mul_of_one_le_right hm'.le ((one_le_div hd').mpr hdl))
  have hbase : base m d = √(m*(log m/d)) := max_eq_left h1
  have hTe := excess_draws (T:=T) (d:=d) hm hT
  rw [hbase] at hTe
  have hTM : T*√(d:ℝ) = √(m*log m)*exp (excess m T d) := by
    have h3 : √((m:ℝ)*(log m/d))*√d = √(m*log m) := by
      rw [← sqrt_mul (by positivity)]; congr 1; field_simp
    calc T*√(d:ℝ) = √((m:ℝ)*(log m/d))*exp (excess m T d)*√d := by rw [← hTe]
      _ = (√((m:ℝ)*(log m/d))*√d)*exp (excess m T d) := by ring
      _ = _ := by rw [h3]
  refine ⟨hTM,?_,?_⟩
  · rw [hTe]
    exact h1.trans (le_mul_of_one_le_right (sqrt_nonneg _) (one_le_exp hA))
  · rw [← hTM]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_sqrt.mpr hd1)

/-- Relations between the reach and the excess when the reach is less than d. -/
theorem late_facts {d A u γ ε l : ℝ} (hd1 : 1 ≤ d) (hA1 : 1 ≤ A) (hγ : 0 < γ) (hε : 0 < ε)
    (hu0 : 0 < u) (hu2 : min (d^2) (d*(2*A)/2) ≤ u^2) (hγA : (5/γ)^2 ≤ A) (hεA : 1/ε ≤ A)
    (h1 : ε/8 < l/(8*u^2)) (h2 : (1+γ)*u < d) :
    d*A ≤ u^2 ∧ u^2 ≤ l/ε ∧ d ≤ l ∧ 5 ≤ γ*u ∧ A ≤ u := by
  have hd' : 0 < d := by linarith
  have hA0 : 0 < A := by linarith
  have hud' : u < d := lt_of_le_of_lt (le_mul_of_one_le_left hu0.le (by linarith)) h2
  have hdA : d*A ≤ u^2 := by
    rcases min_choice (d^2) (d*(2*A)/2) with h | h <;> rw [h] at hu2
    · exact absurd (pow_lt_pow_left₀ hud' hu0.le two_ne_zero) (not_lt.mpr hu2)
    · linarith
  have hul : u^2 ≤ l/ε := by
    rw [lt_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hε]
    linarith
  refine ⟨hdA,hul,?_,?_,?_⟩
  · have h4 : d*(1/ε) ≤ l*(1/ε) := by
      have h5 : d*(1/ε) ≤ d*A := by gcongr
      have h6 : l/ε = l*(1/ε) := by ring
      linarith
    exact le_of_mul_le_mul_right h4 (by positivity)
  · have hsA : √A ≤ u := by
      refine sqrt_le_iff.mpr ⟨hu0.le,le_trans ?_ hdA⟩
      exact le_mul_of_one_le_left hA0.le hd1
    have h3 : 5/γ ≤ √A := le_sqrt_of_sq_le hγA
    rw [div_le_iff₀ hγ] at h3
    calc (5:ℝ) ≤ √A*γ := h3
      _ ≤ u*γ := by gcongr
      _ = _ := mul_comm _ _
  · have h3 : u*A ≤ u*u := by
      calc u*A ≤ d*A := by gcongr
        _ ≤ u^2 := hdA
        _ = _ := sq u
    exact le_of_mul_le_mul_left h3 hu0

theorem reach_pos {d x : ℝ} (hd : 0 < d) (hx : 0 < x) : 0 < reach d x := by
  refine (reach_nonneg hd.le hx.le).lt_of_ne fun h => ?_
  have h1 := reach_low hd hx.le
  rw [← h] at h1
  have : 0 < min (d^2) (d*x/2) := lt_min (by positivity) (by positivity)
  norm_num at h1
  rcases h1 with h2 | h2 <;> nlinarith

/-- Theorem 5, lower bound with twice the excess: S ≥ (1-ε) D(2A). -/
theorem short_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ A₀ : ℝ, ∀ᶠ m : ℕ in atTop,
    ∀ T d : ℕ, 0 < d → 0 < T → A₀ ≤ excess m T d →
      (1-ε)*leading m d (2*excess m T d) ≤ drawCost m T d := by
  obtain ⟨κ,hκ,hN⟩ := near_lower (ε:=ε/3) (by positivity) (by linarith)
  obtain ⟨γ,hγd⟩ : ∃ γ, γ = ε/30 := ⟨_,rfl⟩
  have hγ : 0 < γ := by rw [hγd]; positivity
  refine ⟨1+2/γ^2+(8/(γ*κ))^2+(5/γ)^2+3/ε,?_⟩
  have hL : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hN,exact_lower (ε:=ε/3) (by positivity) (by linarith),
    lower_small (ε:=ε/3) (by positivity) (by linarith),hL.eventually_ge_atTop 1,
    hL.eventually_ge_atTop ((320*(√(1/(ε/3))+1)/(ε/3))^2),eventually_gt_atTop 0]
    with m hN hE hS hl1 hlb hm T d hd hT hA
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  set A := excess m T d with hAd
  have p1 : 0 ≤ 2/γ^2 := by positivity
  have p2 : 0 ≤ (8/(γ*κ))^2 := by positivity
  have p3 : 0 ≤ (5/γ)^2 := by positivity
  have p4 : 0 ≤ 3/ε := by positivity
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  set l := log (m:ℝ) with hl
  have hl0 : 0 < l := by linarith
  set u := reach d (2*A) with hu
  have hud : u ≤ d := reach_le hd'.le (by linarith)
  have hu2 : min ((d:ℝ)^2) (d*(2*A)/2) ≤ u^2 := reach_low hd' (by linarith)
  have hu0 : 0 < u := reach_pos hd' (by linarith)
  have hlead : leading m d (2*A) = 2*√(m*V (l/(8*u^2))) := rfl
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
  · obtain ⟨hdA,hul,hdl,h5u,hAu⟩ := late_facts (ε:=ε/3) hd1 hA1 hγ (by positivity) hu0 hu2
      (by linarith) (by rw [one_div_div]; linarith) h1 h2
    obtain ⟨v,g,s,hg0,hsv,hvd,hdvs,hg1,hs1,hs2,hcost⟩ := order_choice hd hA1 hγ h2 hdA h5u hu0
      fun w hw => le_csSup allowed_bounded hw
    obtain ⟨hTM,hTm,hTle⟩ := draws_form hm hd hT hdl hA0.le
    have hlog := draws_log (ε:=ε/3) hm hT (by positivity) hl hl1 hAu hu0.le hul hTle
      (le_sqrt_of_sq_le hlb)
    have hleak := leak_small (T:=T) (s:=s) hd hγ hA0 hu0 hdA (by linarith)
      (le_sqrt_of_sq_le (by linarith : (8/(γ*κ))^2 ≤ A)) hκ hg1 hs1
      (sqrt_pos.mpr (by positivity : 0 < (m:ℝ)*l)) hcost hA1 hTM
    have hfin := hN T d s v g hTm hlog hdl hg0 hsv hvd hdvs hleak
    refine value_near hε hε1 (c:=1+3*γ) (by linarith) (by rw [hγd]; linarith)
      (by positivity) ?_ hfin
    have hs0 : (0:ℝ) < s := hu0.trans_le hs1
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := pow_le_pow_left₀ hs0.le hs2 2
    calc _ = 8*l*(s:ℝ)^2 := by ring
      _ ≤ 8*l*((1+3*γ)*u)^2 := by gcongr
      _ = _ := by ring

#print axioms short_lower
end JointRanks.Degree
