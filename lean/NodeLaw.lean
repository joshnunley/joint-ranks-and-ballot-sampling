import CircleBound
import HideClose

/-! The two measures of the lower bound. They live on the points x = ‖1-z‖²/4 for the
roots of unity z of order 2s, one on the even indices and one on the odd ones. -/
noncomputable section
namespace JointRanks.Node
open Finset JointRanks.Circle JointRanks.Hide

variable {s h n : ℕ}

def place (s t : ℕ) : ℝ := ‖1-root s^t‖^2/4
def taper (s h t : ℕ) : ℝ := ‖ev (geo h) (root s^t)‖^4/(h:ℝ)^4

theorem place_low (s t : ℕ) : 0 ≤ place s t := by unfold place; positivity

theorem place_other (hs : 0 < s) (t : ℕ) : 1-place s t = ‖1+root s^t‖^2/4 := by
  have := parallelogram (root s^t)
  rw [root_norm hs] at this
  unfold place; linarith

theorem place_high (hs : 0 < s) (t : ℕ) : place s t ≤ 1 := by
  have h1 := place_other hs t
  have : 0 ≤ ‖1+root s^t‖^2/4 := by positivity
  linarith

theorem taper_low (s h t : ℕ) : 0 ≤ taper s h t := by unfold taper; positivity

theorem taper_high (hs : 0 < s) (hh : 0 < h) (t : ℕ) : taper s h t ≤ 1 := by
  have h1 := geo_size (h:=h) (w:=root s^t) (g:=1) (fun a _ => by rw [root_norm hs,one_pow])
  rw [mul_one] at h1
  exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) h1 4)

theorem taper_zero (hh : 0 < h) : taper s h 0 = 1 := by
  have hh' : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  unfold taper
  rw [ev_geo]
  simp [hh']

/-- The odd nodes carry total mass at most one after division by x. -/
theorem odd_total (hs : 0 < s) : ∑ t ∈ range (2*s), (if Even t then 0 else 1/(place s t)) ≤ (s:ℝ)^2 ∧
    ∀ t, ¬Even t → 0 < place s t := by
  have hodd (t : ℕ) (ht : ¬Even t) : ‖ev (geo s) (root s^t)‖^2*place s t = 1 := by
    have h1 : (∑ a ∈ range s, (root s^t)^a)*(1-root s^t) = 1-(root s^t)^s := geom_sum_mul_neg _ s
    have h2 : (root s^t)^s = -1 := by
      rw [← pow_mul,mul_comm,pow_mul,root_half hs,(Nat.not_even_iff_odd.mp ht).neg_one_pow]
    have h3 : ‖ev (geo s) (root s^t)‖*‖1-root s^t‖ = 2 := by
      rw [ev_geo,← norm_mul,h1,h2]; norm_num
    unfold place
    calc _ = (‖ev (geo s) (root s^t)‖*‖1-root s^t‖)^2/4 := by ring
      _ = _ := by rw [h3]; norm_num
  have hpos (t : ℕ) (ht : ¬Even t) : 0 < place s t := by
    refine (place_low s t).lt_of_ne fun h => ?_
    have := hodd t ht
    rw [← h] at this; simp at this
  refine ⟨?_,hpos⟩
  have h4 : ∑ t ∈ range (2*s), ‖ev (geo s) (root s^t)‖^2 = 2*(s:ℝ)^2 := by
    have h5 := geo_mean (M:=2*s) (h:=s) (by omega) 1
    have e (t : ℕ) : spot (2*s) 1 t = root s^t := by unfold spot root; simp
    simp only [e,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at h5
    rw [h5]; push_cast; ring
  have h6 : ∑ t ∈ range (2*s), ((if t = 0 then (s:ℝ)^2 else 0)+
      (if Even t then 0 else 1/(place s t))) ≤ ∑ t ∈ range (2*s), ‖ev (geo s) (root s^t)‖^2 := by
    refine sum_le_sum fun t _ => ?_
    by_cases ht : Even t
    · rw [if_pos ht,add_zero]
      split
      · rename_i h0
        rw [h0,ev_geo]; simp
      · positivity
    · have h0 : t ≠ 0 := fun h => ht (by rw [h]; exact Even.zero)
      rw [if_neg ht,if_neg h0,zero_add]
      have := hpos t ht
      rw [div_le_iff₀ this,hodd t ht]
  rw [sum_add_distrib,h4,sum_ite_eq' (range (2*s)) 0,if_pos (mem_range.mpr (by omega))] at h6
  linarith

abbrev Index (s : ℕ) := Option (Fin (2*s))

def at' (s : ℕ) : Index s → ℝ
  | none => 0
  | some t => place s t
def evenLaw (s h : ℕ) : Index s → ℝ
  | none => 0
  | some t => if Even t.val then taper s h t/(s:ℝ)^2 else 0
def oddMass (s h : ℕ) (t : ℕ) : ℝ :=
  if Even t then 0 else taper s h t/((s:ℝ)^2*place s t)
def oddLaw (s h : ℕ) : Index s → ℝ
  | none => 1-∑ t : Fin (2*s), oddMass s h t
  | some t => oddMass s h t

theorem oddMass_low (s h t : ℕ) : 0 ≤ oddMass s h t := by
  unfold oddMass
  split
  · exact le_rfl
  · exact div_nonneg (taper_low _ _ _) (mul_nonneg (by positivity) (place_low _ _))

theorem oddMass_total (hs : 0 < s) (hh : 0 < h) : ∑ t : Fin (2*s), oddMass s h t ≤ 1 := by
  obtain ⟨h1,h2⟩ := odd_total hs
  have hs' : (0:ℝ) < (s:ℝ)^2 := by positivity
  rw [← Finset.sum_range (oddMass s h)]
  calc _ ≤ ∑ t ∈ range (2*s), (if Even t then 0 else 1/(place s t))/(s:ℝ)^2 := by
        refine sum_le_sum fun t _ => ?_
        unfold oddMass
        split
        · simp
        · rename_i ht
          have := h2 t ht
          rw [div_div,mul_comm (place s t)]
          exact div_le_div_of_nonneg_right (taper_high hs hh t) (by positivity)
    _ ≤ (s:ℝ)^2/(s:ℝ)^2 := by rw [← sum_div]; exact div_le_div_of_nonneg_right h1 hs'.le
    _ = 1 := div_self hs'.ne'

theorem even_count (s : ℕ) (q : ℝ) : ∑ t ∈ range (2*s), (if Even t then q else 0) = s*q := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2*(s+1) = 2*s+1+1 by ring,sum_range_succ,sum_range_succ,ih,if_pos (even_two_mul s),
      if_neg (by simp)]
    push_cast; ring

theorem node_pair (hs : 0 < s) (hh : 0 < h) : Pair (at' s) (oddLaw s h) (evenLaw s h) := by
  have hs0 : 0 < s := hs
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hc (i) : 0 ≤ evenLaw s h i := by
    rcases i with _ | t
    · exact le_rfl
    · change 0 ≤ if Even t.val then _ else _
      split
      · exact div_nonneg (taper_low _ _ _) (by positivity)
      · exact le_rfl
  refine ⟨?_,?_,?_,hc,?_,?_,?_⟩
  · rintro (_ | t); exacts [le_rfl,place_low _ _]
  · rintro (_ | t); exacts [zero_le_one,place_high hs0 _]
  · rintro (_ | t)
    · exact sub_nonneg.mpr (oddMass_total hs0 hh)
    · exact oddMass_low _ _ _
  · rw [Fintype.sum_option]
    change 1-_+_ = (1:ℝ)
    exact sub_add_cancel _ _
  · refine sum_pos' (fun i _ => hc i) ⟨some ⟨0,by omega⟩,mem_univ _,?_⟩
    change 0 < if Even 0 then taper s h 0/(s:ℝ)^2 else 0
    rw [if_pos Even.zero,taper_zero hh]; positivity
  · rw [Fintype.sum_option]
    change 0+_ ≤ (1:ℝ)
    rw [zero_add]
    calc ∑ t : Fin (2*s), evenLaw s h (some t) ≤
        ∑ t : Fin (2*s), (if Even t.val then 1/(s:ℝ)^2 else 0) := by
          refine sum_le_sum fun t _ => ?_
          change (if Even t.val then _ else _) ≤ _
          split
          · exact div_le_div_of_nonneg_right (taper_high hs0 hh _) (by positivity)
          · exact le_rfl
      _ = 1/(s:ℝ) := by
          rw [← Finset.sum_range (fun t => if Even t then 1/(s:ℝ)^2 else 0),even_count]
          field_simp
      _ ≤ 1 := by rw [div_le_one (by linarith)]; exact hs'

/-- The disagreement is an alternating sum. -/
theorem node_miss (hs : 0 < s) (hh : 0 < h) {j : ℕ} (hj : j ≤ n) :
    miss n (at' s) (oddLaw s h) (evenLaw s h) j = 1/((s:ℝ)^2*(h:ℝ)^4*4^n)*
      |∑ t ∈ range (2*s), (-1:ℝ)^t*(‖ev (geo h) (root s^t)‖^4*
        ((‖1-root s^t‖^2)^j*(‖1+root s^t‖^2)^(n-j)))| := by
  have hq : (0:ℝ) ≤ 1/((s:ℝ)^2*(h:ℝ)^4*4^n) := by positivity
  suffices hkey : mom (evenLaw s h) (at' s) j (n-j) - mom (oddLaw s h) (at' s) (j+1) (n-j) =
      1/((s:ℝ)^2*(h:ℝ)^4*4^n)*∑ t ∈ range (2*s), (-1:ℝ)^t*(‖ev (geo h) (root s^t)‖^4*
        ((‖1-root s^t‖^2)^j*(‖1+root s^t‖^2)^(n-j))) by
    unfold miss
    rw [hkey,abs_mul,abs_of_nonneg hq]
  unfold mom
  rw [Fintype.sum_option,Fintype.sum_option]
  have e0 : at' s none = 0 := rfl
  have e1 : evenLaw s h none = 0 := rfl
  rw [e0,e1,zero_mul,zero_add,pow_succ,mul_zero,zero_mul,mul_zero,zero_add,← sum_sub_distrib]
  rw [Finset.sum_range,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  change (if Even t.val then taper s h t/(s:ℝ)^2 else 0)*(place s t^j*(1-place s t)^(n-j)) -
    (if Even t.val then 0 else taper s h t/((s:ℝ)^2*place s t))*
      (place s t^(j+1)*(1-place s t)^(n-j)) = _
  have e2 : place s t^j*(1-place s t)^(n-j) =
      (‖1-root s^t.val‖^2)^j*(‖1+root s^t.val‖^2)^(n-j)/4^n := by
    rw [place_other hs]
    unfold place
    rw [div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hj]
  have hs' : (s:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have hh' : (h:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  by_cases ht : Even t.val
  · rw [if_pos ht,if_pos ht,zero_mul,sub_zero,e2,ht.neg_one_pow]
    unfold taper; field_simp
  · have hp := (odd_total hs).2 t ht
    rw [if_neg ht,if_neg ht,zero_mul,zero_sub,(Nat.not_even_iff_odd.mp ht).neg_one_pow]
    have e3 : taper s h t/((s:ℝ)^2*place s t)*(place s t^(j+1)*(1-place s t)^(n-j)) =
        taper s h t/(s:ℝ)^2*(place s t^j*(1-place s t)^(n-j)) := by
      rw [pow_succ]; field_simp; ring
    rw [e3,e2]
    unfold taper; field_simp

/-- Nodes of high order agree exactly. -/
theorem node_same (hn : n < s) {j : ℕ} (hj : j ≤ n) :
    mom (evenLaw s 1) (at' s) j (n-j) = mom (oddLaw s 1) (at' s) (j+1) (n-j) := by
  have hs : 0 < s := by omega
  have h1 := alternate (h:=1) hs hj
  rw [picked_empty (by omega),sum_empty,mul_zero] at h1
  have h2 := node_miss hs one_pos hj
  rw [le_antisymm h1 (abs_nonneg _),mul_zero] at h2
  exact sub_eq_zero.mp (abs_eq_zero.mp h2)

/-- Tapered nodes agree up to an exponentially small error. -/
theorem node_near {v : ℕ} (hh : 0 < h) (hs : s = v+(2*h+2)) (hv : v < n) (hn : n ≤ v*s) :
    ∑ j : Fin (n+1), ((j.val:ℝ)+1)*(n.choose j*miss n (at' s) (oddLaw s h) (evenLaw s h) j) ≤
      8*((h:ℝ)^2+2*n)/(s*(h:ℝ)^3)*Real.exp (-Degree.cost n v) := by
  have hs0 : 0 < s := by omega
  have h1 := taper_sum hh hs hv hn
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs0
  have hh' : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have h2 : ∑ j : Fin (n+1), ((j.val:ℝ)+1)*(n.choose j*miss n (at' s) (oddLaw s h) (evenLaw s h) j) =
      1/((s:ℝ)^2*(h:ℝ)^4*4^n)*∑ i ∈ range (n+1), ((i:ℝ)+1)*(n.choose i*
        |∑ t ∈ range (2*s), (-1:ℝ)^t*(‖ev (geo h) (root s^t)‖^4*
          ((‖1-root s^t‖^2)^i*(‖1+root s^t‖^2)^(n-i)))|) := by
    rw [Finset.sum_range (n:=n+1),mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [node_miss hs0 hh (Nat.lt_succ_iff.mp j.isLt)]; ring
  rw [h2]
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

/-- Nodes other than zero are not too close to zero. -/
theorem place_far (hs : 0 < s) {t : ℕ} (h0 : 0 < t) (ht : t < 2*s) : 1/(4*(s:ℝ)^2) ≤ place s t := by
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  set z := root s^t with hz
  have hz1 : ‖z‖ = 1 := root_norm hs t
  have hne : z ≠ 1 := (root_primitive hs).pow_ne_one_of_pos_of_lt h0.ne' ht
  have h1 : ∑ a ∈ range (2*s), z^a = 0 := by
    have h2 : z^(2*s) = 1 := by
      rw [hz,← pow_mul,mul_comm,pow_mul,(root_primitive hs).pow_eq_one,one_pow]
    rw [geom_sum_eq hne,h2,sub_self,zero_div]
  have h3 (a : ℕ) : ‖1-z^a‖ ≤ a*‖1-z‖ := by
    rw [← geom_sum_mul_neg z a,norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
    simp [hz1]
  have h4 : (2*s:ℝ) ≤ (2*s)*((2*s)*‖1-z‖)/2 := by
    have h5 : ((2*s:ℕ):ℂ) = ∑ a ∈ range (2*s), (1-z^a) := by
      rw [sum_sub_distrib,h1]; simp
    have h6 : ((2*s:ℕ):ℝ) ≤ ∑ a ∈ range (2*s), (a:ℝ)*‖1-z‖ := by
      rw [← Complex.norm_natCast (2*s),h5]
      exact (norm_sum_le _ _).trans (sum_le_sum fun a _ => h3 a)
    have h7 : ∑ a ∈ range (2*s), (a:ℝ) ≤ (2*s)*(2*s)/2 := by
      have h8 := Finset.sum_range_id_mul_two (2*s)
      have h9 : (((∑ a ∈ range (2*s), a)*2:ℕ):ℝ) = ((2*s*(2*s-1):ℕ):ℝ) := by rw [h8]
      rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_mul (2*s) (2*s-1)] at h9
      have h10 : ((2*s-1:ℕ):ℝ) ≤ ((2*s:ℕ):ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      push_cast at h9 h10
      nlinarith
    rw [← sum_mul] at h6
    have h8 := mul_le_mul_of_nonneg_right h7 (norm_nonneg (1-z))
    push_cast at h6
    linarith
  have h11 : 1 ≤ s*‖1-z‖ := by
    have : (2*s:ℝ)*1 ≤ (2*s)*(s*‖1-z‖) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  unfold place
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [pow_le_pow_left₀ zero_le_one h11 2]

#print axioms JointRanks.Node.node_pair
#print axioms JointRanks.Node.node_same
#print axioms JointRanks.Node.node_near
#print axioms JointRanks.Node.place_far
end JointRanks.Node
