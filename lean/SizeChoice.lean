import DegreeRate
import KernelCoeff
import DeepUpper

/-! Choice of the degree, of the group sizes and of the sample sizes. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real

theorem cost_nonneg {n v : ℝ} (hn : 0 < n) (h0 : 0 ≤ v) (h1 : v ≤ n) : 0 ≤ cost n v :=
  mul_nonneg hn.le (rate_nonneg (div_nonneg h0 hn.le) ((div_le_one hn).mpr h1))

/-- Passing from d to a slightly smaller n and from r to a slightly smaller v lowers the cost. -/
theorem cost_shrink {d r n v κ : ℝ} (hd : 0 < d) (hr0 : 0 ≤ r) (hr : r ≤ d) (hn : 0 < n)
    (hnd : n ≤ d) (hv0 : 0 ≤ v) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (h : v*d ≤ κ*r*n) :
    cost n v ≤ κ*cost d r := by
  have h1 : v/n ≤ κ*(r/d) := by
    rw [div_le_iff₀ hn]
    calc v = v*d/d := by field_simp
      _ ≤ κ*r*n/d := by gcongr
      _ = _ := by ring
  have hy0 : 0 ≤ r/d := div_nonneg hr0 hd.le
  have hy1 : r/d ≤ 1 := (div_le_one hd).mpr hr
  have hx0 : 0 ≤ v/n := div_nonneg hv0 hn.le
  have h2 : v/n ≤ r/d := h1.trans (mul_le_of_le_one_left hy0 hκ1)
  have h3 : rate (v/n) ≤ κ*rate (r/d) := by
    rcases hy0.eq_or_lt with hy | hy
    · have : v/n = 0 := le_antisymm (h2.trans hy.ge) hx0
      rw [this,← hy,rate_zero,mul_zero]
    · have h4 := rate_linear hx0 h2 hy1
      refine le_of_mul_le_mul_right ?_ hy
      calc _ ≤ rate (r/d)*(v/n) := h4
        _ ≤ rate (r/d)*(κ*(r/d)) := mul_le_mul_of_nonneg_left h1 (rate_nonneg hy0 hy1)
        _ = _ := by ring
  have h5 := rate_nonneg hy0 hy1
  unfold cost
  calc n*rate (v/n) ≤ n*(κ*rate (r/d)) := mul_le_mul_of_nonneg_left h3 hn.le
    _ ≤ d*(κ*rate (r/d)) := mul_le_mul_of_nonneg_right hnd (mul_nonneg hκ h5)
    _ = _ := by ring

theorem floor_half {x : ℝ} (h : 1 ≤ x) : x/2 ≤ (⌊x⌋₊:ℝ) := by
  have h1 := Nat.sub_one_lt_floor x
  have h2 : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).mpr h
  linarith

/-- Rounding facts for the choice of the sizes, in terms of a = ξd and b = ξr. -/
theorem size_facts {d r a b w n₀ v : ℝ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hda : 8*a ≤ d) (hrb : 8*b ≤ r) (hab : r-4*b ≤ d-4*a) (hw1 : w ≤ a) (hn1 : n₀ ≤ d-3*a)
    (hn2 : d-3*a-1 < n₀) (hv1 : v ≤ r-4*b) (hv2 : r-4*b-1 < v) :
    0 < v ∧ 0 < n₀ ∧ v < n₀+1 ∧ n₀ ≤ d-2*w ∧ r-5*b ≤ v ∧ v ≤ r ∧ a ≤ d-2*w+1-n₀ :=
  ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- The choice for many positions. -/
theorem degree_choice {ξ A : ℝ} {d : ℕ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/8) (hA : 0 ≤ A)
    (hd : 2 ≤ ξ*d) (hr : 1 ≤ ξ*reach d A) : ∃ w n n₀ v : ℕ, 2*w+n = d ∧ ξ*d/2 ≤ w ∧ 0 < v ∧
      (1-5*ξ)*reach d A ≤ v ∧ v ≤ n₀ ∧ n₀ ≤ n ∧ 2*cost n₀ v ≤ (1-ξ/2)*A ∧ (n:ℝ)+1 ≤ 2*d ∧
      (v:ℝ) ≤ reach d A ∧ ((n:ℝ)+1)/((n:ℝ)+1-n₀) ≤ 2/ξ ∧ (w:ℝ) ≤ ξ*d := by
  have hd0 : (0:ℝ) < d := by
    by_contra h
    have : ξ*d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hξ.le (not_lt.mp h)
    linarith
  obtain ⟨r0,r1,r2⟩ := reach_mem hd0.le hA
  generalize reach d A = r at *
  have f1 : 8*(ξ*d) ≤ d := by
    have := mul_le_mul_of_nonneg_right hξ1 hd0.le; linarith
  have f2 : 8*(ξ*r) ≤ r := by
    have := mul_le_mul_of_nonneg_right hξ1 r0; linarith
  have f3 : r-4*(ξ*r) ≤ d-4*(ξ*d) := by
    have := mul_le_mul_of_nonneg_left r1 (show 0 ≤ 1-4*ξ by linarith); linarith
  have hw1 : (⌊ξ*d⌋₊:ℝ) ≤ ξ*d := Nat.floor_le (by positivity)
  have hw2 := floor_half (show 1 ≤ ξ*d by linarith)
  have hn1 : (⌊(d:ℝ)-3*(ξ*d)⌋₊:ℝ) ≤ d-3*(ξ*d) := Nat.floor_le (by linarith)
  have hn2 : (d:ℝ)-3*(ξ*d)-1 < ⌊(d:ℝ)-3*(ξ*d)⌋₊ := Nat.sub_one_lt_floor _
  have hv1 : (⌊r-4*(ξ*r)⌋₊:ℝ) ≤ r-4*(ξ*r) := Nat.floor_le (by linarith)
  have hv2 : r-4*(ξ*r)-1 < ⌊r-4*(ξ*r)⌋₊ := Nat.sub_one_lt_floor _
  generalize ⌊ξ*d⌋₊ = w at *
  generalize ⌊(d:ℝ)-3*(ξ*d)⌋₊ = n₀ at *
  generalize ⌊r-4*(ξ*r)⌋₊ = v at *
  obtain ⟨c1,c2,c3,c4,c5,c6,c7⟩ := size_facts hd hr f1 f2 f3 hw1 hn1 hn2 hv1 hv2
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg _
  have hwd : 2*w ≤ d := by
    have : 2*(w:ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hn : ((d-2*w:ℕ):ℝ) = d-2*w := by push_cast [Nat.cast_sub hwd]; ring
  have hvn : v ≤ n₀ := by
    have h2 : v < n₀+1 := by exact_mod_cast c3
    omega
  have hnn : n₀ ≤ d-2*w := by
    have h1 : (n₀:ℝ) ≤ ((d-2*w:ℕ):ℝ) := by rw [hn]; exact c4
    exact_mod_cast h1
  refine ⟨w,d-2*w,n₀,v,by omega,hw2,Nat.cast_pos.mp c1,by linarith,hvn,hnn,?_,?_,c6,?_,hw1⟩
  · have h1 : cost n₀ v ≤ (1-ξ/2)*cost d r := by
      refine cost_shrink hd0 r0 r1 c2 (by linarith) c1.le (by linarith) (by linarith) ?_
      have h2 : (d:ℝ)-4*(ξ*d) ≤ (1-ξ/2)*n₀ := by
        have h3 : ξ/2*n₀ ≤ ξ/2*d := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
      calc (v:ℝ)*d ≤ (r-4*(ξ*r))*d := mul_le_mul_of_nonneg_right hv1 hd0.le
        _ = r*(d-4*(ξ*d)) := by ring
        _ ≤ r*((1-ξ/2)*n₀) := mul_le_mul_of_nonneg_left h2 r0
        _ = _ := by ring
    have h2 := mul_le_mul_of_nonneg_left r2 (show 0 ≤ 1-ξ/2 by linarith)
    linarith
  · rw [hn]; linarith
  · rw [hn,div_le_div_iff₀ (by linarith) hξ]
    have h3 := mul_nonneg hξ.le hw0
    linarith

theorem demand_long {ξ A κ E d u n v C : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1) (hA : 0 ≤ A) (hκ : 1 ≤ κ)
    (hE0 : 0 ≤ E) (hE : 2*E ≤ (1-ξ/2)*A) (hd : 0 < d) (hu : ξ*d/2 ≤ u) (hn0 : 0 ≤ n) (hn : n+1 ≤ 2*d)
    (hv : 0 < v) (hv2 : v^2 ≤ d*A) (hC : C = (n+1)*(κ*exp E/(2*v^2))) :
    demand u n v C ≤ 5*κ^2/ξ*((1+A)*exp ((1-ξ/2)*A)) := by
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hn1 : 0 < n+1 := by linarith
  have he1 : 1 ≤ exp E := one_le_exp hE0
  have he2 : exp E^2 ≤ exp ((1-ξ/2)*A) := by rw [← exp_nat_mul]; exact exp_le_exp.mpr (by push_cast; linarith)
  set X := exp ((1-ξ/2)*A) with hX
  have hX1 : 1 ≤ X := one_le_exp (mul_nonneg (by linarith) hA)
  have hnu : (n+1)/u ≤ 4/ξ := by
    rw [div_le_div_iff₀ hu0 hξ]
    nlinarith
  have h1 : v^2/u ≤ 2*A/ξ := by
    rw [div_le_div_iff₀ hu0 hξ]
    nlinarith
  have h2 : v^2*C/u = (n+1)/u*(κ*exp E/2) := by rw [hC]; field_simp
  have h3 : v^4*C^2/(u*(n+1)) = (n+1)/u*(κ^2*exp E^2/4) := by rw [hC]; field_simp; norm_num
  have h2' : v^2*C/u ≤ 4/ξ*(κ^2*X/2) := by
    rw [h2]
    have : exp E ≤ X := le_trans (by nlinarith) he2
    gcongr
    nlinarith
  have h3' : v^4*C^2/(u*(n+1)) ≤ 4/ξ*(κ^2*X/4) := by rw [h3]; gcongr
  have hκ2 : 1 ≤ κ^2 := one_le_pow₀ hκ
  have hξi : 1 ≤ 1/ξ := by rw [le_div_iff₀ hξ]; linarith
  have hB : 1 ≤ 1/ξ*κ^2 := one_le_mul_of_one_le_of_one_le hξi hκ2
  have h0 : 1 ≤ 1/ξ*κ^2*X := one_le_mul_of_one_le_of_one_le hB hX1
  have h1' : 2*A/ξ ≤ 2*(1/ξ*κ^2)*(A*X) := by
    have h4 : A ≤ A*X := le_mul_of_one_le_right hA hX1
    calc 2*A/ξ = 2*(1/ξ*1)*A := by ring
      _ ≤ _ := by gcongr
  have h5 : 0 ≤ 1/ξ*κ^2*(A*X) := by positivity
  unfold demand
  calc _ ≤ 1/ξ*κ^2*X+2*(1/ξ*κ^2)*(A*X)+4/ξ*(κ^2*X/2)+4/ξ*(κ^2*X/4) := by linarith
    _ = 4*(1/ξ*κ^2*X)+2*(1/ξ*κ^2*(A*X)) := by ring
    _ ≤ 5*(1/ξ*κ^2*X)+5*(1/ξ*κ^2*(A*X)) := by linarith
    _ = _ := by ring

/-- One coefficient bound for all small degrees. -/
theorem bern_finite (D : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ d < D, ∀ i ≤ d-1,
    |bern (d-1) d i| ≤ C/((i:ℝ)+1) := by
  refine ⟨∑ d ∈ range D, ∑ i ∈ range (D+1), |bern (d-1) d i| * ((i:ℝ)+1),by positivity,?_⟩
  intro d hd i hi
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (single_le_sum (f:=fun d => ∑ i ∈ range (D+1), |bern (d-1) d i| * ((i:ℝ)+1))
    (fun d _ => by positivity) (mem_range.mpr hd))
  exact single_le_sum (f:=fun i => |bern (d-1) d i| * ((i:ℝ)+1)) (fun i _ => by positivity)
    (mem_range.mpr (by omega))

theorem demand_short {d D C : ℝ} (hd0 : 0 < d) (hD : d ≤ D) (hC : 0 ≤ C) :
    demand 1 (d-1) d C ≤ 1+D^2+D^2*C+D^3*C^2 := by
  unfold demand
  have e : d^4*C^2/(1*(d-1+1)) = d^3*C^2 := by
    rw [one_mul,sub_add_cancel]; field_simp
  rw [e,div_one,div_one]
  gcongr

/-- Sizes for all d and all large A. -/
theorem probe_choice {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/8) (H₀ : ℕ) : ∃ (D : ℕ) (Q A₀ : ℝ),
    0 < Q ∧ 2 ≤ A₀ ∧ ∀ (d : ℕ) (A : ℝ), 0 < d → A₀ ≤ A → ∃ (h u n v : ℕ) (C : ℝ), 0 < u ∧ 0 < v ∧
      v ≤ n+1 ∧ h+u+n = d ∧ 0 ≤ C ∧ (∀ i ≤ n, |bern n v i| ≤ C/((i:ℝ)+1)) ∧
      demand u n v C ≤ Q*((1+A)*exp ((1-ξ/2)*A)) ∧ (1-5*ξ)*reach d A ≤ v ∧ (D ≤ d → H₀ ≤ h) := by
  set D := ⌈(2*(H₀:ℝ)+2)/ξ^2⌉₊ with hD
  obtain ⟨C₀,hC0,hC⟩ := bern_finite D
  set κ := 9+16*√(2/ξ) with hκ
  have hκ1 : 1 ≤ κ := by have := sqrt_nonneg (2/ξ); linarith
  set Q₂ := 1+(D:ℝ)^2+(D:ℝ)^2*C₀+(D:ℝ)^3*C₀^2 with hQ₂
  have hQ20 : 0 < Q₂ := by positivity
  refine ⟨D,5*κ^2/ξ+Q₂,2*D+2,by positivity,?_,?_⟩
  · have : (0:ℝ) ≤ D := Nat.cast_nonneg _
    linarith
  intro d A hd0 hA
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd0
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  have hDn : (0:ℝ) ≤ D := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  have hX : 1 ≤ exp ((1-ξ/2)*A) := one_le_exp (mul_nonneg (by linarith) hA0)
  have hW : 1 ≤ (1+A)*exp ((1-ξ/2)*A) := one_le_mul_of_one_le_of_one_le (by linarith) hX
  have hW0 : 0 ≤ (1+A)*exp ((1-ξ/2)*A) := by linarith
  have hκξ : 0 ≤ 5*κ^2/ξ := by positivity
  rcases lt_or_ge d D with hdD | hdD
  · have hdD' : (d:ℝ) ≤ D := Nat.cast_le.mpr hdD.le
    refine ⟨0,1,d-1,d,C₀,one_pos,hd0,by omega,by omega,hC0,hC d hdD,?_,?_,fun h => absurd hdD (not_lt.mpr h)⟩
    · have h1 := demand_short hd' hdD' hC0
      rw [Nat.cast_sub hd0,Nat.cast_one]
      calc _ ≤ Q₂ := h1
        _ ≤ (5*κ^2/ξ+Q₂)*1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hW (by linarith)
    · have h1 := reach_le hd'.le hA0
      have h2 := reach_nonneg hd'.le hA0
      nlinarith
  · have h1 : (2*(H₀:ℝ)+2)/ξ^2 ≤ d := (Nat.le_ceil _).trans (Nat.cast_le.mpr hdD)
    rw [div_le_iff₀ (by positivity)] at h1
    have hH : (0:ℝ) ≤ H₀ := Nat.cast_nonneg _
    have hdξ : 2*(H₀:ℝ)+2 ≤ ξ*d := by
      have : ξ^2*d ≤ ξ*d := mul_le_mul_of_nonneg_right (by nlinarith) hd'.le
      linarith
    have hr0 := reach_nonneg hd'.le hA0
    have hr : 1 ≤ ξ*reach d A := by
      have h2 := reach_low hd' hA0
      have h3 : (d:ℝ) ≤ min ((d:ℝ)^2) (d*A/2) := le_min (by nlinarith) (by nlinarith)
      have h4 : 1 ≤ (ξ*reach d A)^2 := by
        rw [mul_pow]
        calc 1 ≤ ξ^2*d := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
      by_contra h
      have h5 := pow_lt_one₀ (mul_nonneg hξ.le hr0) (not_le.mp h) two_ne_zero
      linarith
    obtain ⟨w,n,n₀,v,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,_⟩ := degree_choice hξ hξ1 hA0 (by linarith) hr
    have hv' : (0:ℝ) < v := Nat.cast_pos.mpr c3
    have hw0 : (0:ℝ) < w := lt_of_lt_of_le (by positivity) c2
    have hn₀ : (0:ℝ) < n₀ := Nat.cast_pos.mpr (c3.trans_le c5)
    refine ⟨w,w,n,v,((n:ℝ)+1)*(κ*exp (cost n₀ v)/(2*(v:ℝ)^2)),Nat.cast_pos.mp hw0,c3,by omega,
      by omega,by positivity,fun i hi => ?_,?_,c4,fun _ => ?_⟩
    · refine (bern_bound c3 c5 c6 hi).trans ?_
      have h9 : 9+16*√(((n:ℝ)+1)/((n:ℝ)+1-n₀)) ≤ κ := by
        have := sqrt_le_sqrt c10; linarith
      calc _ ≤ ((n:ℝ)+1)/((i:ℝ)+1)*(κ*exp (cost n₀ v)/(2*(v:ℝ)^2)) := by gcongr
        _ = _ := by ring
    · refine (demand_long (κ:=κ) hξ (by linarith) hA0 hκ1
        (cost_nonneg hn₀ hv'.le (Nat.cast_le.mpr c5)) c7 hd' c2 (Nat.cast_nonneg _) c8 hv'
        ((pow_le_pow_left₀ hv'.le c9 2).trans (reach_square hd' hA0)) rfl).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) hW0
    · have : (H₀:ℝ) ≤ w := by linarith
      exact_mod_cast this

#print axioms JointRanks.Degree.probe_choice
end JointRanks.Degree
