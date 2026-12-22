import ProbePlan

/-! Consecutive blocks whose ends grow by a factor 1 + ξ. -/
noncomputable section
namespace JointRanks.Degree
open Finset Real

def grow (ξ : ℝ) (k : ℕ) : ℕ → ℕ
  | 0 => k
  | i+1 => ⌈(1+ξ)*grow ξ k i⌉₊

theorem grow_low {ξ : ℝ} (hξ : 0 ≤ ξ) (k i : ℕ) : (1+ξ)^i*k ≤ grow ξ k i := by
  induction i with
  | zero => simp [grow]
  | succ i ih =>
    refine le_trans ?_ (Nat.le_ceil _)
    rw [pow_succ']
    calc _ = (1+ξ)*((1+ξ)^i*k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith)

theorem grow_ge {ξ : ℝ} (hξ : 0 ≤ ξ) (k i : ℕ) : k ≤ grow ξ k i := by
  have h := grow_low hξ k i
  have h1 : (1:ℝ) ≤ (1+ξ)^i := one_le_pow₀ (by linarith)
  exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg k) h1).trans h

theorem plan_exists {m h u n k J : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (hξ1 : ξ ≤ 1/2) (hu : 0 < u)
    (hh : h ≤ k) (hn : n+1 ≤ k) (huk : (u:ℝ) ≤ ξ*k) (hk : 1 ≤ ξ*k) (hkJ : k < J) (hJ : 2*J ≤ m) :
    ∃ D : Plan m, D.h = h ∧ D.u = u ∧ D.n = n ∧ D.cut 0 = k ∧
      (∀ i < D.b, (D.cut (i+1):ℝ) ≤ (1+2*ξ)*D.cut i) ∧ J ≤ D.cut D.b ∧ D.cut D.b ≤ 2*J ∧
      (D.b:ℝ) ≤ 1+2*log J/ξ := by
  have hk0 : 0 < k := by omega
  have hk0' : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hJ0 : (0:ℝ) < J := Nat.cast_pos.mpr (by omega)
  have hlog : ξ/2 ≤ log (1+ξ) := by
    refine le_trans ?_ (le_log_one_add_of_nonneg hξ.le)
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  have hl0 : 0 < log (1+ξ) := by linarith
  have hex : ∃ i, J ≤ grow ξ k i := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (J:ℝ) (show 1 < 1+ξ by linarith)
    refine ⟨i,?_⟩
    have := grow_low hξ.le k i
    have h1 : (J:ℝ) ≤ grow ξ k i :=
      hi.le.trans ((le_mul_of_one_le_right (by positivity) hk0').trans this)
    exact_mod_cast h1
  set b := Nat.find hex with hb
  have hb1 : J ≤ grow ξ k b := Nat.find_spec hex
  have hb0 : 0 < b := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0] at hb1
    exact absurd hb1 (not_le.mpr hkJ)
  have hlt : grow ξ k (b-1) < J := not_le.mp (Nat.find_min hex (Nat.sub_lt hb0 one_pos))
  have hstep (i : ℕ) : (grow ξ k (i+1):ℝ) ≤ (1+2*ξ)*grow ξ k i ∧
      (1+ξ)*grow ξ k i ≤ grow ξ k (i+1) := by
    have h1 : (k:ℝ) ≤ grow ξ k i := Nat.cast_le.mpr (grow_ge hξ.le k i)
    have h2 := mul_le_mul_of_nonneg_left h1 hξ.le
    have h3 : (0:ℝ) ≤ (1+ξ)*grow ξ k i := by positivity
    refine ⟨?_,Nat.le_ceil _⟩
    have h4 : (grow ξ k (i+1):ℝ) < (1+ξ)*grow ξ k i+1 := Nat.ceil_lt_add_one h3
    linarith
  have hend : grow ξ k b ≤ 2*J := by
    have h1 := (hstep (b-1)).1
    rw [Nat.sub_add_cancel hb0] at h1
    have h2 : (grow ξ k (b-1):ℝ) ≤ J := Nat.cast_le.mpr hlt.le
    have h3 : (grow ξ k b:ℝ) ≤ 2*J := by
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1+2*ξ)
      nlinarith
    exact_mod_cast h3
  refine ⟨⟨b,h,u,n,grow ξ k,hb0,hu,hh,fun i _ => ?_,hend.trans hJ,fun i _ => ?_,hn⟩,
    rfl,rfl,rfl,rfl,fun i _ => (hstep i).1,hb1,hend,?_⟩
  · have h1 := (hstep i).2
    have h2 : (k:ℝ) ≤ grow ξ k i := Nat.cast_le.mpr (grow_ge hξ.le k i)
    have h3 : (u:ℝ)+grow ξ k i ≤ grow ξ k (i+1) := by
      have := mul_le_mul_of_nonneg_left h2 hξ.le
      linarith
    have h4 : u+grow ξ k i ≤ grow ξ k (i+1) := by exact_mod_cast h3
    omega
  · have h1 := (hstep i).1
    have h2 : (grow ξ k (i+1):ℝ) ≤ 2*grow ξ k i :=
      h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    exact_mod_cast h2
  · have h1 : (1+ξ)^(b-1) ≤ (J:ℝ) := by
      have h2 := grow_low hξ.le k (b-1)
      have h3 : (grow ξ k (b-1):ℝ) ≤ J := Nat.cast_le.mpr hlt.le
      exact (le_mul_of_one_le_right (by positivity) hk0').trans (h2.trans h3)
    have h2 := log_le_log (by positivity) h1
    rw [log_pow,Nat.cast_sub hb0,Nat.cast_one] at h2
    have hb1' : (0:ℝ) ≤ (b:ℝ)-1 := by
      have : (1:ℝ) ≤ b := by exact_mod_cast hb0
      linarith
    have h3 : ((b:ℝ)-1)*(ξ/2) ≤ log J := (mul_le_mul_of_nonneg_left hlog hb1').trans h2
    change (b:ℝ) ≤ _
    rw [← sub_le_iff_le_add',le_div_iff₀ hξ]
    linarith

#print axioms JointRanks.Degree.plan_exists
end JointRanks.Degree
