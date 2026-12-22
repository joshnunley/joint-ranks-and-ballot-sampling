import CircleMean
import DegreeCost
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The weighted alternating sums decay like exp (-F(n,v)) for patterns of degree n
and nodes of order s = v+2h+2. -/
noncomputable section
namespace JointRanks.Circle
open Finset Real

theorem side_sum (S : Finset ℕ) (j : ℕ → ℕ) (hj : Set.InjOn j S) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    ∑ k ∈ S, q^(j k) ≤ (1-q)⁻¹ := by
  rw [← sum_image (f:=fun i => q^i) hj,← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun i _ => pow_nonneg h0 i

theorem picked_side {s D k : ℕ} (hs : 0 < s) (hk : k ∈ picked s D) :
    (D ≤ k ∧ ∃ j, k = D+(s+2*s*j)) ∨ (k < D ∧ ∃ j, D = k+(s+2*s*j)) := by
  obtain ⟨hk1,c,hc⟩ := mem_filter.mp hk
  have hk1 := mem_range.mp hk1
  have e1 : (2*s-1)*D+D = 2*s*D := by
    rw [← Nat.succ_mul]; congr 1; omega
  rcases le_or_gt D k with h | h
  · refine .inl ⟨h,c-D-1,?_⟩
    have h1 : D < c := by
      by_contra hn
      have := Nat.mul_le_mul_left (2*s) (not_lt.mp hn)
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt h1
    have e2 : 2*s*(D+j+1) = 2*s*D+2*s*j+2*s := by ring
    rw [show D+j+1-D-1 = j by omega]
    omega
  · refine .inr ⟨h,D-c,?_⟩
    have h1 : c ≤ D := by
      by_contra hn
      have h2 := Nat.mul_le_mul_left (2*s) (not_le.mp hn)
      have e2 : 2*s*(D+1) = 2*s*D+2*s := by ring
      have : 2*s*(D+1) ≤ 2*s*c := h2
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h1
    have e2 : 2*s*(c+j) = 2*s*c+2*s*j := by ring
    rw [show c+j-c = j by omega]
    omega

/-- Total over the picked indices of a bound that decays away from the centre. -/
theorem picked_sum {s D : ℕ} (hs : 0 < s) {F : ℕ → ℝ} {B τ : ℝ} (hB : 0 ≤ B) (h0 : 0 ≤ τ)
    (h1 : τ^(2*s) ≤ 1/2) (hup : ∀ e, D+e ≤ 2*D → F (D+e) ≤ B*τ^e)
    (hdown : ∀ k e, D = k+e → F k ≤ B*τ^e) : ∑ k ∈ picked s D, F k ≤ 4*B*τ^s := by
  set q := τ^(2*s) with hq
  have hq0 : 0 ≤ q := pow_nonneg h0 _
  have hq1 : q < 1 := by linarith
  have hinv : (1-q)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have key (S : Finset ℕ) (j : ℕ → ℕ) (hj : Set.InjOn j S) (hF : ∀ k ∈ S, F k ≤ B*τ^(s+2*s*j k)) :
      ∑ k ∈ S, F k ≤ 2*(B*τ^s) := by
    calc _ ≤ ∑ k ∈ S, B*τ^s*q^(j k) := sum_le_sum fun k hk => (hF k hk).trans_eq (by
          rw [pow_add,pow_mul]; ring)
      _ = B*τ^s*∑ k ∈ S, q^(j k) := by rw [mul_sum]
      _ ≤ B*τ^s*2 := mul_le_mul_of_nonneg_left ((side_sum S j hj hq0 hq1).trans hinv) (by positivity)
      _ = _ := by ring
  have hs2 : 0 < 2*s := by omega
  have e1 (j : ℕ) : (s+2*s*j)/(2*s) = j := by
    rw [Nat.add_mul_div_left _ _ hs2,Nat.div_eq_of_lt (by omega),zero_add]
  rw [← sum_filter_add_sum_filter_not (picked s D) (fun k => D ≤ k)]
  have a1 : ∑ k ∈ (picked s D).filter (fun k => D ≤ k), F k ≤ 2*(B*τ^s) := by
    refine key _ (fun k => (k-D)/(2*s)) (fun k hk l hl h => ?_) fun k hk => ?_
    · obtain ⟨hk1,hk2⟩ := mem_filter.mp (mem_coe.mp hk)
      obtain ⟨hl1,hl2⟩ := mem_filter.mp (mem_coe.mp hl)
      rcases picked_side hs hk1 with ⟨_,i,hi⟩ | ⟨h3,_⟩
      · rcases picked_side hs hl1 with ⟨_,j,hj⟩ | ⟨h3,_⟩
        · have h : (k-D)/(2*s) = (l-D)/(2*s) := h
          rw [show k-D = s+2*s*i by omega,show l-D = s+2*s*j by omega,e1,e1] at h
          rw [hi,hj,h]
        · omega
      · omega
    · obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
      rcases picked_side hs hk1 with ⟨_,i,hi⟩ | ⟨h3,_⟩
      · have h4 := mem_range.mp (mem_filter.mp hk1).1
        change F k ≤ B*τ^(s+2*s*((k-D)/(2*s)))
        rw [show k-D = s+2*s*i by omega,e1]
        rw [hi]
        exact hup _ (by omega)
      · omega
  have a2 : ∑ k ∈ (picked s D).filter (fun k => ¬D ≤ k), F k ≤ 2*(B*τ^s) := by
    refine key _ (fun k => (D-k)/(2*s)) (fun k hk l hl h => ?_) fun k hk => ?_
    · obtain ⟨hk1,hk2⟩ := mem_filter.mp (mem_coe.mp hk)
      obtain ⟨hl1,hl2⟩ := mem_filter.mp (mem_coe.mp hl)
      rcases picked_side hs hk1 with ⟨h3,_⟩ | ⟨_,i,hi⟩
      · omega
      · rcases picked_side hs hl1 with ⟨h3,_⟩ | ⟨_,j,hj⟩
        · omega
        · have h : (D-k)/(2*s) = (D-l)/(2*s) := h
          rw [show D-k = s+2*s*i by omega,show D-l = s+2*s*j by omega,e1,e1] at h
          rw [h] at hi
          omega
    · obtain ⟨hk1,hk2⟩ := mem_filter.mp hk
      rcases picked_side hs hk1 with ⟨h3,_⟩ | ⟨_,i,hi⟩
      · omega
      · change F k ≤ B*τ^(s+2*s*((D-k)/(2*s)))
        rw [show D-k = s+2*s*i by omega,e1]
        exact hdown k _ hi
  calc _ ≤ 2*(B*τ^s)+2*(B*τ^s) := add_le_add a1 a2
    _ = _ := by ring

/-- The weighted alternating sum on a circle of radius ρ. -/
theorem alternate_sum {s h n : ℕ} (hs : 0 < s) (hh : 0 < h) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (h1 : ρ⁻¹^(2*s) ≤ 1/2) :
    ∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*|∑ t ∈ range (2*s), (-1:ℝ)^t*
      (‖ev (geo h) (root s^t)‖^4*((‖1-root s^t‖^2)^i*(‖1+root s^t‖^2)^(n-i)))|) ≤
      8*s*(h*(h^2+2*n))*((2*(ρ+ρ⁻¹))^n*ρ^(2*h+2)*ρ⁻¹^s) := by
  have hρ0 : 0 < ρ := by linarith
  set D := 2*(h-1)+n with hD
  let F (k : ℕ) : ℝ := ∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*|(shape h n i).coeff k|)
  set H : ℝ := h*(h^2+2*n) with hH
  have hH0 : 0 ≤ H := by positivity
  set B := (2*(ρ+ρ⁻¹))^n*ρ^(2*h+2)*H with hB
  have hB0 : 0 ≤ B := by positivity
  have hup (e : ℕ) (he : D+e ≤ 2*D) : F (D+e) ≤ B*ρ⁻¹^e := by
    have h2 := pattern_coeff (h:=h) (n:=n) hh hρ0 (g:=ρ^h)
      (fun a ha => pow_le_pow_right₀ hρ ha) (D+e) (by omega)
    rw [← le_div_iff₀ (by positivity)] at h2
    refine h2.trans_eq ?_
    have e1 : 2*(1+ρ^2) = 2*(ρ+ρ⁻¹)*ρ := by field_simp; ring
    have e2 : (ρ^h)^4 = ρ^(2*h+2)*ρ^(2*(h-1)) := by
      rw [← pow_mul,← pow_add]; congr 1; omega
    rw [e1,mul_pow,e2,hB,hD,pow_add ρ _ e,pow_add ρ _ n,inv_pow]
    field_simp
    rw [hH]
  have hdown (k e : ℕ) (hk : D = k+e) : F k ≤ B*ρ⁻¹^e := by
    have h2 := pattern_coeff (h:=h) (n:=n) hh (inv_pos.mpr hρ0) (g:=1)
      (fun a _ => pow_le_one₀ (inv_pos.mpr hρ0).le (inv_le_one_of_one_le₀ hρ)) k (by omega)
    rw [← le_div_iff₀ (by positivity)] at h2
    refine h2.trans ?_
    have e1 : 2*(1+ρ⁻¹^2) = 2*(ρ+ρ⁻¹)*ρ⁻¹ := by field_simp
    have e3 : ρ⁻¹^n/ρ⁻¹^k = ρ^(2*(h-1))*ρ⁻¹^e := by
      rw [inv_pow,inv_pow,inv_pow]
      field_simp
      rw [← pow_add,← pow_add,show k+e = n+2*(h-1) by omega]
    calc _ = (2*(ρ+ρ⁻¹))^n*H*(ρ⁻¹^n/ρ⁻¹^k) := by rw [e1,mul_pow]; ring
      _ = (2*(ρ+ρ⁻¹))^n*ρ^(2*(h-1))*H*ρ⁻¹^e := by rw [e3]; ring
      _ ≤ _ := by
        rw [hB]
        have : ρ^(2*(h-1)) ≤ ρ^(2*h+2) := pow_le_pow_right₀ hρ (by omega)
        gcongr
  have h3 := picked_sum (D:=D) hs hB0 (inv_pos.mpr hρ0).le h1 hup hdown
  calc _ ≤ ∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*
        (2*s*∑ k ∈ picked s D, |(shape h n i).coeff k|)) := by
        refine sum_le_sum fun i hi => ?_
        have := alternate (h:=h) hs (Nat.lt_succ_iff.mp (mem_range.mp hi))
        gcongr
    _ = 2*s*∑ k ∈ picked s D, F k := by
        unfold F
        rw [sum_comm,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        simp only [← mul_sum]; ring
    _ ≤ 2*s*(4*B*ρ⁻¹^s) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by rw [hB]; ring

/-- The best radius for degree v. -/
def radius (x : ℝ) : ℝ := √((1+x)/(1-x))

theorem radius_facts {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : 1 ≤ radius x ∧
    log (radius x) = (log (1+x)-log (1-x))/2 ∧ (radius x+(radius x)⁻¹)/2 = (1-x)⁻¹*(radius x)⁻¹ := by
  have p1 : 0 < 1-x := by linarith
  have p2 : 0 < 1+x := by linarith
  have h2 : 1 ≤ (1+x)/(1-x) := by rw [le_div_iff₀ p1]; linarith
  have h3 : 1 ≤ radius x := by
    have := sqrt_le_sqrt h2
    rwa [sqrt_one] at this
  have h4 : radius x^2 = (1+x)/(1-x) := sq_sqrt (by positivity)
  have h5 : 0 < radius x := by linarith
  refine ⟨h3,?_,?_⟩
  · unfold radius
    rw [log_sqrt (by positivity),log_div p2.ne' p1.ne']
  · field_simp
    rw [h4]; field_simp; ring

theorem radius_value {n v : ℕ} (hv : v < n) :
    ((radius ((v:ℝ)/n)+(radius ((v:ℝ)/n))⁻¹)/2)^n*(radius ((v:ℝ)/n))⁻¹^v =
      exp (-Degree.cost n v) := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  set x := (v:ℝ)/n with hx
  have h0 : 0 ≤ x := by positivity
  have h1 : x < 1 := (div_lt_one hn).mpr (by exact_mod_cast hv)
  obtain ⟨h2,h3,h4⟩ := radius_facts h0 h1
  have p : 0 < radius x := by linarith
  have p1 : 0 < 1-x := by linarith
  have hv : (v:ℝ) = n*x := by rw [hx]; field_simp
  rw [h4,← exp_log (by positivity : 0 < ((1-x)⁻¹*(radius x)⁻¹)^n*(radius x)⁻¹^v)]
  congr 1
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_mul (by positivity) (by positivity),
    log_inv,log_inv,h3]
  unfold Degree.cost Degree.rate
  rw [← hx,hv]; ring

theorem radius_small {n v s : ℕ} (hv : v < n) (hs : n ≤ v*s) :
    (radius ((v:ℝ)/n))⁻¹^(2*s) ≤ 1/2 := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  set x := (v:ℝ)/n with hx
  have h0 : 0 ≤ x := by positivity
  have h1 : x < 1 := (div_lt_one hn).mpr (by exact_mod_cast hv)
  have p1 : 0 < 1-x := by linarith
  have h4 : radius x^2 = (1+x)/(1-x) := sq_sqrt (by positivity)
  rw [pow_mul,inv_pow,h4,inv_div]
  have h5 : (1-x)/(1+x) ≤ exp (-x) := by
    refine (div_le_self p1.le (by linarith)).trans ?_
    linarith [add_one_le_exp (-x)]
  have h6 : 1 ≤ x*s := by
    rw [hx,div_mul_eq_mul_div,le_div_iff₀ hn,one_mul]; exact_mod_cast hs
  calc _ ≤ exp (-x)^s := pow_le_pow_left₀ (by positivity) h5 s
    _ = exp (-(x*s)) := by rw [← exp_nat_mul]; congr 1; ring
    _ ≤ exp (-1) := exp_le_exp.mpr (by linarith)
    _ ≤ 1/2 := by
      rw [exp_neg,one_div]
      refine inv_anti₀ (by norm_num) ?_
      linarith [add_one_le_exp (1:ℝ)]

/-- The estimate for nodes of order v+2h+2. -/
theorem taper_sum {n v h s : ℕ} (hh : 0 < h) (hs : s = v+(2*h+2)) (hv : v < n) (hn : n ≤ v*s) :
    ∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*|∑ t ∈ range (2*s), (-1:ℝ)^t*
      (‖ev (geo h) (root s^t)‖^4*((‖1-root s^t‖^2)^i*(‖1+root s^t‖^2)^(n-i)))|) ≤
      8*s*(h*(h^2+2*n))*(4^n*exp (-Degree.cost n v)) := by
  have hx1 : (v:ℝ)/n < 1 := (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast hv)
  obtain ⟨h1,_,_⟩ := radius_facts (x:=(v:ℝ)/n) (by positivity) hx1
  refine (alternate_sum (n:=n) (by omega) hh h1 (radius_small hv hn)).trans_eq ?_
  rw [← radius_value hv]
  set ρ := radius ((v:ℝ)/n)
  have hρ : 0 < ρ := by linarith
  have e1 : ρ⁻¹^s = ρ⁻¹^v*ρ⁻¹^(2*h+2) := by rw [hs,pow_add]
  have e2 : (2*(ρ+ρ⁻¹))^n = 4^n*((ρ+ρ⁻¹)/2)^n := by rw [← mul_pow]; congr 1; ring
  rw [e1,e2]
  have e3 : ρ^(2*h+2)*ρ⁻¹^(2*h+2) = 1 := by rw [← mul_pow,mul_inv_cancel₀ hρ.ne',one_pow]
  linear_combination (8*s*(h*(h^2+2*n))*(4^n*((ρ+ρ⁻¹)/2)^n)*ρ⁻¹^v)*e3

#print axioms taper_sum
end JointRanks.Circle
