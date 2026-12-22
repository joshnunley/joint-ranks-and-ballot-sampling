import ChebBound

/-! Alternating sums over roots of unity. The nodes of the lower bound are points
z on the unit circle, with x = ‖1-z‖²/4. The alternating sum of a polynomial in x picks out
coefficients of high index, and these are small on a larger circle. -/
noncomputable section
namespace JointRanks.Circle
open Finset Polynomial

def geo (h : ℕ) : ℝ[X] := ∑ a ∈ range h, X^a

/-- The pattern with i flags and n-i gaps, tapered by the fourth power of a geometric sum. -/
def shape (h n i : ℕ) : ℝ[X] := geo h^4*((1-X)^(2*i)*(1+X)^(2*(n-i)))

abbrev ev (Q : ℝ[X]) (z : ℂ) : ℂ := Q.eval₂ Complex.ofRealHom z

variable {h n i s : ℕ} {z : ℂ}

theorem ev_geo (h : ℕ) (z : ℂ) : ev (geo h) z = ∑ a ∈ range h, z^a := by
  unfold ev geo
  rw [eval₂_finsetSum]
  simp

theorem ev_shape (h n i : ℕ) (z : ℂ) :
    ev (shape h n i) z = ev (geo h) z^4*((1-z)^(2*i)*(1+z)^(2*(n-i))) := by
  unfold ev shape
  simp only [eval₂_mul,eval₂_pow,eval₂_sub,eval₂_add,eval₂_one,eval₂_X]

theorem geo_degree (h : ℕ) : (geo h).natDegree ≤ h-1 := by
  refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
  have := mem_range.mp ha
  rw [natDegree_X_pow]; omega

theorem shape_degree (hi : i ≤ n) : (shape h n i).natDegree ≤ 2*(2*(h-1)+n) := by
  have h1 : ((1-X:ℝ[X])^(2*i)).natDegree ≤ 2*i := by
    refine natDegree_pow_le.trans ?_
    have : (1-X:ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    calc _ ≤ 2*i*1 := Nat.mul_le_mul_left _ this
      _ = _ := mul_one _
  have h2 : ((1+X:ℝ[X])^(2*(n-i))).natDegree ≤ 2*(n-i) := by
    refine natDegree_pow_le.trans ?_
    have : (1+X:ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    calc _ ≤ 2*(n-i)*1 := Nat.mul_le_mul_left _ this
      _ = _ := mul_one _
  have h3 : (geo h^4).natDegree ≤ 4*(h-1) := natDegree_pow_le.trans
    (Nat.mul_le_mul_left _ (geo_degree h))
  unfold shape
  refine natDegree_mul_le.trans ((add_le_add h3 (natDegree_mul_le.trans (add_le_add h1 h2))).trans ?_)
  omega

theorem conj_unit (hz : ‖z‖ = 1) : z*(starRingEnd ℂ) z = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]; simp

theorem norm_conj (w : ℂ) : ((‖w‖^2:ℝ):ℂ) = w*(starRingEnd ℂ) w := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem unit_minus (hz : ‖z‖ = 1) : (1-z)^2 = -((‖1-z‖^2:ℝ):ℂ)*z := by
  rw [norm_conj]
  simp only [map_sub,map_one]
  linear_combination -(1-z)*conj_unit hz

theorem unit_plus (hz : ‖z‖ = 1) : (1+z)^2 = ((‖1+z‖^2:ℝ):ℂ)*z := by
  rw [norm_conj]
  simp only [map_add,map_one]
  linear_combination -(1+z)*conj_unit hz

theorem unit_geo (hz : ‖z‖ = 1) : ev (geo h) z^2 = ((‖ev (geo h) z‖^2:ℝ):ℂ)*z^(h-1) := by
  rw [norm_conj,sq,mul_assoc]
  congr 1
  rw [ev_geo,map_sum,sum_mul,← sum_range_reflect]
  refine sum_congr rfl fun a ha => ?_
  have ha := mem_range.mp ha
  have h1 : h-1 = a+(h-1-a) := by omega
  rw [map_pow]
  conv_rhs => rw [h1,pow_add]
  rw [← mul_assoc,← mul_pow,mul_comm _ z,conj_unit hz,one_pow,one_mul]

/-- On the unit circle the shape is a power of z times a real number. -/
theorem unit_shape (hz : ‖z‖ = 1) (hi : i ≤ n) : ev (shape h n i) z =
    z^(2*(h-1)+n)*(((-1)^i*(‖ev (geo h) z‖^4*((‖1-z‖^2)^i*(‖1+z‖^2)^(n-i))):ℝ):ℂ) := by
  have e1 : ev (geo h) z^4 = (((‖ev (geo h) z‖^2:ℝ):ℂ)*z^(h-1))^2 := by rw [← unit_geo hz]; ring
  rw [ev_shape,e1,pow_mul,pow_mul,unit_minus hz,unit_plus hz]
  have e2 : z^(2*(h-1)+n) = (z^(h-1))^2*(z^i*z^(n-i)) := by
    rw [← pow_add,Nat.add_sub_of_le hi,← pow_mul,← pow_add]; congr 1; ring
  rw [e2]
  push_cast
  rw [mul_pow,mul_pow,mul_pow,neg_pow]
  ring

/-- The root of unity of order 2s. -/
def root (s : ℕ) : ℂ := Complex.exp (2*Real.pi*Complex.I/((2*s:ℕ):ℂ))

theorem root_primitive (hs : 0 < s) : IsPrimitiveRoot (root s) (2*s) :=
  Complex.isPrimitiveRoot_exp (2*s) (by omega)

theorem root_norm (hs : 0 < s) (t : ℕ) : ‖root s^t‖ = 1 := by
  rw [norm_pow,(root_primitive hs).norm'_eq_one (by omega),one_pow]

theorem root_half (hs : 0 < s) : root s^s = -1 := by
  have h1 : (root s^s)^2 = 1 := by
    rw [← pow_mul,mul_comm]; exact (root_primitive hs).pow_eq_one
  have h2 : root s^s ≠ 1 := (root_primitive hs).pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have h3 : (root s^s-1)*(root s^s+1) = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd (sub_eq_zero.mp h) h2
  · linear_combination h

theorem root_sum (hs : 0 < s) (e : ℕ) :
    ∑ t ∈ range (2*s), (root s^t)^e = if 2*s ∣ e then ((2*s:ℕ):ℂ) else 0 := by
  have hp := root_primitive hs
  have h1 (t : ℕ) : (root s^t)^e = (root s^e)^t := by rw [← pow_mul,← pow_mul,mul_comm]
  simp only [h1]
  split
  · rename_i h
    rw [(hp.pow_eq_one_iff_dvd e).mpr h]; simp
  · rename_i h
    have h2 : root s^e ≠ 1 := fun h3 => h ((hp.pow_eq_one_iff_dvd e).mp h3)
    rw [geom_sum_eq h2,← pow_mul,mul_comm,pow_mul,hp.pow_eq_one,one_pow,sub_self,zero_div]

/-- The indices picked out by the alternating sum. -/
def picked (s D : ℕ) : Finset ℕ := (range (2*D+1)).filter fun k => 2*s ∣ k+(s+(2*s-1)*D)

theorem alternate (hs : 0 < s) (hi : i ≤ n) :
    |∑ t ∈ range (2*s), (-1:ℝ)^t*(‖ev (geo h) (root s^t)‖^4*
      ((‖1-root s^t‖^2)^i*(‖1+root s^t‖^2)^(n-i)))| ≤
      2*s*∑ k ∈ picked s (2*(h-1)+n), |(shape h n i).coeff k| := by
  set D := 2*(h-1)+n with hD
  set Q := shape h n i with hQ
  have hdeg : Q.natDegree < 2*D+1 := Nat.lt_succ_of_le (shape_degree hi)
  let W (t : ℕ) : ℝ := ‖ev (geo h) (root s^t)‖^4*((‖1-root s^t‖^2)^i*(‖1+root s^t‖^2)^(n-i))
  have h1 (t : ℕ) : (((-1)^i*((-1)^t*W t):ℝ):ℂ) = (root s^t)^(s+(2*s-1)*D)*ev Q (root s^t) := by
    rw [hQ,unit_shape (root_norm hs t) hi,← hD]
    have e1 : s+(2*s-1)*D+D = s+2*s*D := by
      have : (2*s-1)*D+D = 2*s*D := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    have e3 := (pow_add (root s^t) (s+(2*s-1)*D) D).symm
    have e2 : (root s^t)^(s+2*s*D) = (-1)^t := by
      rw [pow_add,← pow_mul,← pow_mul,mul_comm t s,pow_mul,root_half hs,
        show t*(2*s*D) = 2*s*(t*D) by ring,pow_mul,(root_primitive hs).pow_eq_one,one_pow,mul_one]
    rw [e1] at e3
    rw [← mul_assoc ((root s^t)^(s+(2*s-1)*D)),e3,e2]
    simp only [W]
    push_cast; ring
  have h2 : (((-1)^i*∑ t ∈ range (2*s),(-1)^t*W t:ℝ):ℂ) =
      ∑ k ∈ picked s D, (Q.coeff k:ℂ)*((2*s:ℕ):ℂ) := by
    rw [mul_sum,Complex.ofReal_sum,sum_congr rfl fun t _ => h1 t]
    simp only [ev,eval₂_eq_sum_range' _ hdeg,mul_sum]
    rw [sum_comm]
    unfold picked
    rw [sum_filter]
    refine sum_congr rfl fun k _ => ?_
    have h3 := root_sum hs (k+(s+(2*s-1)*D))
    calc _ = (Q.coeff k:ℂ)*∑ t ∈ range (2*s), (root s^t)^(k+(s+(2*s-1)*D)) := by
          rw [mul_sum]
          refine sum_congr rfl fun t _ => ?_
          rw [pow_add]
          simp only [Complex.ofRealHom_eq_coe]
          ring
      _ = _ := by rw [h3]; split <;> simp
  have h3 : |∑ t ∈ range (2*s),(-1)^t*W t| = ‖(((-1)^i*∑ t ∈ range (2*s),(-1)^t*W t:ℝ):ℂ)‖ := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow]; simp
  change |∑ t ∈ range (2*s),(-1)^t*W t| ≤ _
  rw [h3,h2]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [norm_mul,Complex.norm_real,Complex.norm_natCast,Real.norm_eq_abs]
  push_cast; ring

/-- Below degree s nothing is picked out. -/
theorem picked_empty {D : ℕ} (h : D < s) : picked s D = ∅ := by
  refine filter_eq_empty_iff.mpr fun k hk hd => ?_
  have hk := mem_range.mp hk
  obtain ⟨q,hq⟩ := hd
  have e1 : (2*s-1)*D+D = 2*s*D := by
    rw [← Nat.succ_mul]; congr 1; omega
  have e2 : k+s+2*s*D = 2*s*q+D := by omega
  have h1 : D < q := by
    by_contra hc
    have := Nat.mul_le_mul_left (2*s) (not_lt.mp hc)
    omega
  have h2 : 2*s*(D+1) ≤ 2*s*q := Nat.mul_le_mul_left _ h1
  have h3 : 2*s*(D+1) = 2*s*D+2*s := by ring
  omega

#print axioms JointRanks.Circle.alternate
#print axioms JointRanks.Circle.picked_empty
end JointRanks.Circle
