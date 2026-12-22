import HideStep
import NodeLaw

/-! Elections that agree exactly on every d positions. The bound holds for any number
of draws. -/
noncomputable section
namespace JointRanks.Hide
open Finset Filter Real JointRanks.Rare JointRanks.Node JointRanks.Reading
open JointRanks.Rankings (later gain later_nonneg)
variable {r : ℕ} {x : Fin r → ℝ} {y : ℝ}

theorem exp_big (C : ℝ) (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ m : ℕ in atTop, C*log (m:ℝ)^n ≤ exp (θ*log m) := by
  have h1 : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  set F : ℝ := ((Nat.factorial (n+1):ℕ):ℝ) with hF
  have hF0 : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  filter_upwards [h1.eventually_ge_atTop (|C| *F/θ^(n+1)),h1.eventually_ge_atTop 0] with m a b
  rw [div_le_iff₀ (by positivity)] at a
  have h2 := pow_div_factorial_le_exp (θ*log (m:ℝ)) (by positivity) (n+1)
  refine le_trans ?_ h2
  rw [← hF,le_div_iff₀ hF0]
  have h3 : 0 ≤ log (m:ℝ)^n := pow_nonneg b n
  calc _ ≤ |C| *log (m:ℝ)^n*F := by gcongr; exact le_abs_self C
    _ = |C| *F*log (m:ℝ)^n := by ring
    _ ≤ log m*θ^(n+1)*log (m:ℝ)^n := mul_le_mul_of_nonneg_right a h3
    _ = _ := by ring

/-- The atom of a pair gives three of the conditions. -/
theorem fine_atom {ι : Type} [Fintype ι] {z a w : ι → ℝ} (h : Pair z a w) (i₀ : ι) (hz : z i₀ = 0)
    {l δ : ℝ} {s b : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) (hl : 1 ≤ l) (hs : 0 < s) (hsl : (s:ℝ) ≤ l)
    (hfar : ∀ i, i ≠ i₀ → w i = 0 ∨ 1/(4*l^2) ≤ z i) (hb : 16/δ*l^4+1 ≤ b)
    (h1 : (1-δ/4)/(s:ℝ)^2 ≤ w i₀) (h2 : w i₀ ≤ 1/(s:ℝ)^2) :
    (1-δ/4)/(s:ℝ)^2 ≤ mom w z 0 (b-1) ∧ mom w z 0 (b-1) ≤ (1+δ/4)/(s:ℝ)^2 ∧
      1/(2*(s:ℝ)^2) ≤ ∑ i, w i := by
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  obtain ⟨t1,t2⟩ := atom_only h i₀ hz hfar (b-1)
  have hb1 : 1 ≤ b := by
    have : (1:ℝ) ≤ b := le_trans (le_add_of_nonneg_left (by positivity)) hb
    exact_mod_cast this
  refine ⟨h1.trans t1,t2.trans ?_,?_⟩
  · have h3 : 16/δ*l^4 ≤ ((b-1:ℕ):ℝ) := by rw [Nat.cast_sub hb1]; push_cast; linarith
    have hl0 : 0 < l := by linarith
    have h4 : exp (-(((b-1:ℕ):ℝ)*(1/(4*l^2)))) ≤ δ/4/(s:ℝ)^2 := by
      have h5 : 4*l^2/δ ≤ ((b-1:ℕ):ℝ)*(1/(4*l^2)) := by
        calc _ = 16/δ*l^4*(1/(4*l^2)) := by field_simp; ring
          _ ≤ _ := by gcongr
      have h6 : exp (-(((b-1:ℕ):ℝ)*(1/(4*l^2)))) ≤ (4*l^2/δ)⁻¹ := by
        rw [exp_neg]
        refine inv_anti₀ (by positivity) (h5.trans ?_)
        linarith [add_one_le_exp (((b-1:ℕ):ℝ)*(1/(4*l^2)))]
      refine h6.trans ?_
      rw [inv_div,div_div]
      exact div_le_div_of_nonneg_left hδ.le (by positivity) (by gcongr)
    calc _ ≤ 1/(s:ℝ)^2+δ/4/(s:ℝ)^2 := add_le_add h2 h4
      _ = _ := by ring
  · refine le_trans ?_ (h1.trans (single_le_sum (fun i _ => h.alt i) (mem_univ i₀)))
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (1:ℝ) ≤ (1-δ/4)*2 := by linarith
    nlinarith [sq_pos_of_pos hs']

/-- The order is at most log m when the argument stays away from zero. -/
theorem order_small {h₀ l : ℝ} {s : ℕ} (h0 : 0 < h₀) (hs : 0 < s) (hl : 1/(2*h₀) ≤ l) (hl0 : 0 < l)
    (h : h₀ ≤ l/(2*(s:ℝ)^2)) : (s:ℝ) ≤ l := by
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  rw [le_div_iff₀ (by positivity)] at h
  rw [div_le_iff₀ (by positivity)] at hl
  refine le_of_sq_le_sq ?_ hl0.le
  have : h₀*(2*(s:ℝ)^2) ≤ h₀*(2*l^2) := by nlinarith
  have := le_of_mul_le_mul_left this h0
  linarith

theorem list_exact {S : ℕ → ℕ → ℕ → ℝ} (hS : Hard S) (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) (hs : ∑ i, x i+y ≤ 1) {h₀ δ : ℝ} (h0 : 0 < h₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) : ∀ᶠ m : ℕ in atTop, ∀ T d : ℕ, 0 < d →
      h₀ ≤ log m/(2*(d:ℝ)^2) →
      (1-δ)/(1+5*δ)*(2*√(m*max 0 (worthOf x y (log m/(2*(d:ℝ)^2))))) ≤ S m T d := by
  obtain ⟨c,hc,hC⟩ := pair_step hx hy hs h0 hδ hδ1
  filter_upwards [hC,master_pow 1 2,master_pow (1/(2*h₀)) 1,exp_big (2*exp r) 2
    (show 0 < δ/8 by positivity),master_pow (2*(16/δ+1)) 6,eventually_gt_atTop 0]
    with m hC ⟨a1,b1⟩ ⟨a2,_⟩ e1 ⟨a3,b3⟩ hm T d hd hh
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  set l := log (m:ℝ) with hl
  have hl0 : 0 < l := by linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hdl : (d:ℝ) ≤ l := order_small h0 hd a2 hl0 hh
  have hR : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hq1 : 1 ≤ √(m:ℝ)/l^2 := by rw [le_div_iff₀ (by positivity)]; exact b1
  set b := ⌊√(m:ℝ)/l^2⌋₊ with hbd
  have hb0 : 0 < b := Nat.floor_pos.mpr hq1
  have hb0' : (0:ℝ) < b := Nat.cast_pos.mpr hb0
  have hb0'' : (1:ℝ) ≤ b := by exact_mod_cast hb0
  have hb1 : (b:ℝ) ≤ √m/l^2 := Nat.floor_le (by positivity)
  have hb2 : √(m:ℝ)/(2*l^2) ≤ b := by
    have h1 := Nat.lt_floor_add_one (√(m:ℝ)/l^2)
    have h2 : √(m:ℝ)/l^2 = 2*(√m/(2*l^2)) := by field_simp
    rw [← hbd] at h1
    linarith
  have hb3 : 16/δ*l^4+1 ≤ b := by
    refine le_trans ?_ hb2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ b3
    have h1 : 1 ≤ l^4 := one_le_pow₀ a1
    calc _ ≤ (16/δ*l^4+l^4)*(2*l^2) := by gcongr
      _ = _ := by ring
  have hlow : (1-δ/4)*(l/2) ≤ log b-r := by
    rw [le_sub_iff_add_le,le_log_iff_exp_le hb0']
    refine le_trans ?_ hb2
    rw [le_div_iff₀ (by positivity)]
    have h1 : √(m:ℝ) = exp (l/2) := by rw [hl,exp_half,exp_log hm']
    have h2 : exp (l/2) = exp ((1-δ/4)*(l/2))*exp (δ/8*l) := by rw [← exp_add]; congr 1; ring
    rw [h1,h2,exp_add]
    calc _ = exp ((1-δ/4)*(l/2))*(2*exp r*l^2) := by ring
      _ ≤ _ := by gcongr
  have hpair : Pair (at' d) (oddLaw d 1) (evenLaw d 1) := node_pair hd one_pos
  have hw0 : evenLaw d 1 (some ⟨0,by omega⟩) = 1/(d:ℝ)^2 := by
    change (if Even 0 then taper d 1 0/(d:ℝ)^2 else 0) = _
    rw [if_pos Even.zero,taper_zero one_pos]
  obtain ⟨f1,f2,f3⟩ := fine_atom hpair (some ⟨0,by omega⟩) (by
      change place d 0 = 0
      unfold place; simp) hδ hδ1 a1 hd hdl (fun i hi => by
      rcases i with _ | t
      · exact .inl rfl
      · refine .inr (le_trans ?_ (place_far hd (t:=t.val) ?_ t.isLt))
        · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
        · refine Nat.pos_of_ne_zero fun h => hi ?_
          congr 1; exact Fin.ext h) hb3
    (by rw [hw0]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)) hw0.le
  obtain ⟨_,g2,_,g4,k,L,o,A,W,_,_,hA,⟨e⟩,hR',hW,hcap,hfin⟩ := hC b d d (Index d) (at' d) (oddLaw d 1)
    (evenLaw d 1) hh {
      pair := hpair
      order := hd
      block := hb0
      upper := (le_div_iff₀ (by positivity)).mp hb1
      lower := hlow
      reads := hdl
      alone := f1
      only := f2
      mass := f3 }
  refine hfin.trans (hS.hide hR' e (by rw [hA]; exact g2) hd (fun j k hj => ?_) hx hy.le hW ?_ T)
  · rw [hA]
    refine favored_same (d:=d) (lt_of_le_of_lt (Nat.cast_nonneg _) g4) (fun j k hj => ?_) hj
    have := node_same (n:=d-1) (s:=d) (by omega) (j:=j) (by omega)
    rwa [show d-1-j = k by omega] at this
  · have := hcap 0 le_rfl zero_le_one
    rwa [add_zero] at this

#print axioms JointRanks.Hide.list_exact
end JointRanks.Hide
