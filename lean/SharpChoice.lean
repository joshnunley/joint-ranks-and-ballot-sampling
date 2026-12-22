import SharpDeep
import TableLimit

/-! Degrees and constants for the sharp case of Theorem 6. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real JointRanks.Reading JointRanks.Rare Filter

/-- The degrees: an even degree 2q close to the reach, with the cost of q at most a quarter. -/
theorem even_choice {ξ B : ℝ} {d : ℕ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/16) (hB : 2 ≤ B) (hd : 2/ξ^2 ≤ d) :
    ∃ w n n₀ q : ℕ, 2*w+n = d ∧ ξ*d/2 ≤ w ∧ (w:ℝ) ≤ ξ*d ∧ 0 < q ∧ 2*q ≤ n₀ ∧ n₀ ≤ n ∧
      (1-6*ξ)*reach d B ≤ ((2*q:ℕ):ℝ) ∧ ((2*q:ℕ):ℝ) ≤ reach d B ∧
      2*cost n₀ ((2*q:ℕ):ℝ) ≤ (1-ξ/2)*B ∧ 4*cost n₀ q ≤ cost n₀ ((2*q:ℕ):ℝ) ∧
      0 ≤ cost n₀ ((2*q:ℕ):ℝ) ∧ (n:ℝ)+1 ≤ 2*d ∧ (d:ℝ)/2 ≤ n ∧ ((n:ℝ)+1)/((n:ℝ)+1-n₀) ≤ 2/ξ := by
  have h1 : 2 ≤ ξ^2*d := by rwa [div_le_iff₀ (by positivity),mul_comm] at hd
  have hd0 : (0:ℝ) < d := by
    by_contra h
    have : (d:ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg d)
    rw [this] at h1; norm_num at h1
  have h2 : 2 ≤ ξ*d := h1.trans (by
    rw [pow_two,mul_assoc]; exact mul_le_of_le_one_left (by positivity) (by linarith))
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast Nat.cast_pos.mp hd0
  have hr0 := reach_nonneg hd0.le (show 0 ≤ B by linarith)
  have hr2 : (d:ℝ) ≤ reach d B^2 :=
    le_trans (le_min (by nlinarith) (by nlinarith)) (reach_low hd0 (by linarith))
  have hr : 1 ≤ ξ*reach d B := by
    refine (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).mp ?_
    rw [mul_pow]
    have : ξ^2*d ≤ ξ^2*reach d B^2 := mul_le_mul_of_nonneg_left hr2 (by positivity)
    linarith
  obtain ⟨w,n,n₀,v,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11⟩ :=
    degree_choice hξ (by linarith) (show 0 ≤ B by linarith) h2 hr
  have hrv : 16 ≤ reach d B := by
    have : ξ*reach d B ≤ 1/16*reach d B := mul_le_mul_of_nonneg_right hξ1 hr0
    linarith
  have hv2 : 2 ≤ v := by
    have h3 : 1/2*reach d B ≤ (1-5*ξ)*reach d B := mul_le_mul_of_nonneg_right (by linarith) hr0
    have : (2:ℝ) ≤ v := by linarith
    exact_mod_cast this
  have hq0 : 0 < v/2 := Nat.div_pos hv2 two_pos
  have hq1 : 2*(v/2) ≤ v := Nat.mul_div_le v 2
  have hq2 : v ≤ 2*(v/2)+1 := by omega
  have hq1' : ((2*(v/2):ℕ):ℝ) ≤ v := Nat.cast_le.mpr hq1
  have hq2' : (v:ℝ) ≤ ((2*(v/2):ℕ):ℝ)+1 := by exact_mod_cast hq2
  have hn0 : (0:ℝ) < n₀ := Nat.cast_pos.mpr (c3.trans_le c5)
  have hvn : (v:ℝ) ≤ n₀ := Nat.cast_le.mpr c5
  have e1 : cost n₀ ((2*(v/2):ℕ):ℝ) ≤ cost n₀ v := by
    have := cost_shrink (d:=n₀) (r:=v) (n:=n₀) (v:=((2*(v/2):ℕ):ℝ)) (κ:=1) hn0 (Nat.cast_nonneg v) hvn
      hn0 le_rfl (Nat.cast_nonneg _) zero_le_one le_rfl (by rw [one_mul]; gcongr)
    linarith
  have e2 := cost_half hn0 (Nat.cast_nonneg (2*(v/2))) (hq1'.trans hvn)
  rw [show ((2*(v/2):ℕ):ℝ)/2 = ((v/2:ℕ):ℝ) by push_cast; ring] at e2
  have hwn : (d:ℝ) = 2*w+n := by exact_mod_cast c1.symm
  have hξd : ξ*d ≤ 1/16*d := mul_le_mul_of_nonneg_right hξ1 hd0.le
  exact ⟨w,n,n₀,v/2,c1,c2,c11,hq0,hq1.trans c5,c6,by linarith,hq1'.trans c9,by linarith,by linarith,
    cost_nonneg hn0 (Nat.cast_nonneg _) (hq1'.trans hvn),c8,by linarith,c10⟩

/-- The factor in the bound for the coefficients. -/
def roof (ξ : ℝ) : ℝ := 9+16*√(2/ξ)

theorem roof_large (ξ : ℝ) : 9 ≤ roof ξ := by
  have := sqrt_nonneg (2/ξ)
  unfold roof; linarith

/-- The two coefficient bounds. -/
theorem coef_choice {ξ E : ℝ} {d n n₀ q : ℕ} (hq : 0 < q) (hqn : 2*q ≤ n₀)
    (hn : n₀ ≤ n) (hnd : (n:ℝ)+1 ≤ 2*d) (hd : (0:ℝ) < d) (hv : (9:ℝ)/128*d ≤ ((2*q:ℕ):ℝ)^2)
    (hE : cost n₀ ((2*q:ℕ):ℝ) = E) (hE4 : 4*cost n₀ q ≤ E)
    (hR : ((n:ℝ)+1)/((n:ℝ)+1-n₀) ≤ 2/ξ) :
    (∀ i ≤ n, |bern n q i| ≤ 57*roof ξ*exp (E/4)/((i:ℝ)+1)) ∧
      ∀ i ≤ n, |bern n (2*q) i| ≤ 15*roof ξ*exp E/((i:ℝ)+1) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hR0 := roof_large ξ
  have hroof : 9+16*√(((n:ℝ)+1)/((n:ℝ)+1-n₀)) ≤ roof ξ := by
    unfold roof; gcongr
  have hv' : (9:ℝ)/128*d ≤ 4*(q:ℝ)^2 := hv.trans_eq (by push_cast; ring)
  constructor
  · intro i hi
    refine (bern_bound hq (by omega) hn hi).trans ?_
    have h1 : ((n:ℝ)+1)/(2*(q:ℝ)^2) ≤ 57 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc _ ≤ ((n:ℝ)+1)/((i:ℝ)+1)*(roof ξ*exp (E/4)/(2*(q:ℝ)^2)) := by gcongr; linarith
      _ = ((n:ℝ)+1)/(2*(q:ℝ)^2)*(roof ξ*exp (E/4)/((i:ℝ)+1)) := by field_simp
      _ ≤ 57*(roof ξ*exp (E/4)/((i:ℝ)+1)) := by gcongr
      _ = _ := by ring
  · intro i hi
    refine (bern_bound (by omega) hqn hn hi).trans ?_
    rw [hE]
    have h0 : (0:ℝ) < ((2*q:ℕ):ℝ) := by positivity
    have h1 : ((n:ℝ)+1)/(2*((2*q:ℕ):ℝ)^2) ≤ 15 := by rw [div_le_iff₀ (by positivity)]; linarith
    calc _ ≤ ((n:ℝ)+1)/((i:ℝ)+1)*(roof ξ*exp E/(2*((2*q:ℕ):ℝ)^2)) := by gcongr
      _ = ((n:ℝ)+1)/(2*((2*q:ℕ):ℝ)^2)*(roof ξ*exp E/((i:ℝ)+1)) := by field_simp
      _ ≤ 15*(roof ξ*exp E/((i:ℝ)+1)) := by gcongr
      _ = _ := by ring

/-- The divisor of κ in the small number a. -/
def divisor (ξ : ℝ) : ℝ := 72*roof ξ+96/ξ^2+112

theorem divisor_large {ξ : ℝ} : 760 ≤ divisor ξ ∧ 72*roof ξ ≤ divisor ξ ∧
    96/ξ^2 ≤ divisor ξ := by
  have h1 := roof_large ξ
  have h2 : 0 ≤ 96/ξ^2 := by positivity
  unfold divisor
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Products with a stay below one, or below κ. -/
theorem divisor_use {ξ κ A : ℝ} (hκ : 0 < κ) (_hκ1 : κ ≤ 1/2) (hA : 0 ≤ A) :
    0 < κ/(divisor ξ*(1+A)) ∧ (∀ x, 0 ≤ x → x ≤ divisor ξ*(1+A) → κ/(divisor ξ*(1+A))*x ≤ κ) := by
  obtain ⟨h1,_⟩ := divisor_large (ξ:=ξ)
  have h2 : 0 < divisor ξ*(1+A) := by positivity
  refine ⟨by positivity,fun x hx hx1 => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ h2]
  exact mul_le_mul_of_nonneg_left hx1 hκ.le

#print axioms JointRanks.Degree.even_choice
#print axioms JointRanks.Degree.coef_choice
end JointRanks.Degree
