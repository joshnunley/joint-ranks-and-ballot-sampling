import ListStrict

/-! The error of the finite programs for the limit function: lists of length at most r with
amounts in multiples of 1/K lose at most √(2μ/(r+1)) + H_r/K. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real JointRanks.Reading JointRanks.Rankings JointRanks.Stationary

/-- The mean returns of lists of length at most r with amounts in multiples of 1/K. -/
def coarse (r K : ℕ) (μ : ℝ) : Set ℝ := {h | ∃ (k N : ℕ) (P : Fin N → Ballot k) (z : Fin k → ℝ)
  (s : Fin N → Fin k → ℝ), 0 < N ∧ Fits μ P z s ∧ (∀ v i, r ≤ i.val → s v i = 0) ∧
    (∀ v i, ∃ c : ℕ, s v i = c/K) ∧ h = (∑ v, gain (s v))/N}

/-- The restricted supremum, written H_{r,K} in the paper. -/
def coarseShare (r K : ℕ) (μ : ℝ) : ℝ := sSup (coarse r K μ)

theorem coarse_returns (r K : ℕ) (μ : ℝ) : coarse r K μ ⊆ returns μ := by
  rintro _ ⟨k,N,P,z,s,hN,h,_,_,rfl⟩
  exact ⟨k,N,P,z,s,hN,h,rfl⟩

theorem coarse_zero {r K : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) : 0 ∈ coarse r K μ := by
  refine ⟨0,1,fun _ => Equiv.refl _,fun _ => 0,fun _ _ => 0,one_pos,
    ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ => le_rfl,fun a => a.elim0,by simpa using hμ⟩,
    fun _ _ _ => rfl,fun _ _ => ⟨0,by simp⟩,?_⟩
  simp [gain]

theorem coarse_le {r K : ℕ} {μ : ℝ} (hμ : 0 ≤ μ) : coarseShare r K μ ≤ share μ :=
  csSup_le_csSup (returns_bounded μ) ⟨0,coarse_zero hμ⟩ (coarse_returns r K μ)

/-- One right rectangle under (1-x)₊. -/
theorem rectangle {R y : ℝ} (hy : 0 ≤ y) :
    y*max (R-y) 0 ≤ ((max R 0)^2-(max (R-y) 0)^2)/2 := by
  rcases le_total (R-y) 0 with h | h
  · rw [max_eq_right h]; have := sq_nonneg (max R 0); linarith
  · rw [max_eq_left h,max_eq_left (by linarith)]; nlinarith

theorem rectangles {q : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j) (n : ℕ) :
    ∑ j ∈ range n, q j*max (rest q (j+1)) 0 ≤ (1-(max (rest q n) 0)^2)/2 := by
  induction n with
  | zero => simp [rest]
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : rest q (n+1) = rest q n-q n := by unfold rest; rw [sum_range_succ]; ring
    have h2 := rectangle (R:=rest q n) (hq n)
    rw [← h1] at h2
    linarith

variable {k N : ℕ} {μ t : ℝ} {P : Fin N → Ballot k} {z : Fin k → ℝ} {s : Fin N → Fin k → ℝ}

/-- The part of a list from position r on. -/
def after (r : ℕ) (f : Fin k → ℝ) : Fin k → ℝ := fun i => if r ≤ i.val then f i else 0

theorem after_le (r : ℕ) {f : Fin k → ℝ} (h : ∀ i, 0 ≤ f i) (i : Fin k) : after r f i ≤ f i := by
  unfold after; split
  exacts [le_rfl,h i]

theorem after_nonneg (r : ℕ) {f : Fin k → ℝ} (h : ∀ i, 0 ≤ f i) (i : Fin k) : 0 ≤ after r f i := by
  unfold after; split
  exacts [h i,le_rfl]

/-- The return after position r on one list. -/
theorem Fits.after_list (h : Fits μ P z s) (ht : 0 < t) (r : ℕ) (v : Fin N) :
    gain (after r (s v)) ≤ ∑ i, t*z (P v i)*later (s v) i+1/(2*t*(r+1)) := by
  set q : Fin k → ℝ := after r fun i => t*z (P v i) with hq
  have hz (i) : 0 ≤ t*z (P v i) := mul_nonneg ht.le (h.cost _)
  have hq0 (i) : 0 ≤ q i := after_nonneg r hz i
  have hf0 := after_nonneg r (h.low v)
  have h1 : ∑ i, q i*later (after r (s v)) i ≤ ∑ i, t*z (P v i)*later (s v) i :=
    sum_le_sum fun i _ => mul_le_mul (after_le r hz i) (later_mono (after_le r (h.low v)) i)
      (later_nonneg hf0 i) (hz i)
  rw [account] at h1
  have h2 : ∑ j ∈ range k, pad (after r (s v)) j*rest (pad q) (j+1)/((j:ℝ)+1) ≤ 1/(2*t*(r+1)) := by
    calc _ ≤ ∑ j ∈ range k, 1/(t*(r+1))*(pad q j*max (rest (pad q) (j+1)) 0) := by
          refine sum_le_sum fun j _ => ?_
          have a1 : 0 ≤ pad (after r (s v)) j := pad_nonneg hf0 j
          have a2 : 0 ≤ pad q j := pad_nonneg hq0 j
          have a3 : t*pad (after r (s v)) j ≤ pad q j := pad_le (fun i => by
            simp only [hq,after]
            split
            · exact mul_le_mul_of_nonneg_left (h.high v i) ht.le
            · simp) j
          rcases lt_or_ge j r with hj | hj
          · have : pad (after r (s v)) j = 0 := by
              unfold pad after
              split
              · rw [if_neg (by simpa using hj)]
              · rfl
            rw [this,zero_mul,zero_div]
            positivity
          · have a4 : (r:ℝ)+1 ≤ (j:ℝ)+1 := by have := Nat.cast_le (α:=ℝ).mpr hj; linarith
            calc _ ≤ pad (after r (s v)) j*max (rest (pad q) (j+1)) 0/((j:ℝ)+1) := by
                  gcongr; exact le_max_left _ _
              _ ≤ pad (after r (s v)) j*max (rest (pad q) (j+1)) 0/((r:ℝ)+1) := by gcongr
              _ = 1/(t*(r+1))*(t*pad (after r (s v)) j*max (rest (pad q) (j+1)) 0) := by field_simp
              _ ≤ _ := by gcongr
      _ = 1/(t*(r+1))*∑ j ∈ range k, pad q j*max (rest (pad q) (j+1)) 0 := by rw [mul_sum]
      _ ≤ 1/(t*(r+1))*(1/2) := by
        refine mul_le_mul_of_nonneg_left ((rectangles (pad_nonneg hq0) k).trans ?_) (by positivity)
        have := sq_nonneg (max (rest (pad q) k) 0)
        linarith
      _ = _ := by field_simp
  rw [gain_pad]
  have h3 : ∑ j ∈ range k, pad (after r (s v)) j/((j:ℝ)+1) =
      ∑ j ∈ range k, pad (after r (s v)) j*(1-rest (pad q) (j+1))/((j:ℝ)+1)+
      ∑ j ∈ range k, pad (after r (s v)) j*rest (pad q) (j+1)/((j:ℝ)+1) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [h3]
  exact add_le_add h1 h2

/-- The mean return after position r. -/
theorem Fits.after_mean (h : Fits μ P z s) (hμ : 0 < μ) (r : ℕ) :
    ∑ v, gain (after r (s v)) ≤ √(2*μ/(r+1))*N := by
  have hx : 0 < 2*μ/((r:ℝ)+1) := by positivity
  set x := √(2*μ/((r:ℝ)+1)) with hxd
  have hx0 : 0 < x := sqrt_pos.mpr hx
  have hx2 : x^2 = 2*μ/((r:ℝ)+1) := sq_sqrt hx.le
  have ht : 0 < x/(2*μ) := by positivity
  have h1 : ∑ v, ∑ i, x/(2*μ)*z (P v i)*later (s v) i ≤ x/(2*μ)*(μ*N) := by
    calc _ = ∑ a, x/(2*μ)*z a*∑ v, later (s v) ((P v).symm a) := by
          simp only [mul_sum]
          rw [sum_comm (s:=univ (α:=Fin k))]
          refine sum_congr rfl fun v _ => ?_
          rw [← Equiv.sum_comp (P v) fun a => x/(2*μ)*z a*later (s v) ((P v).symm a)]
          simp only [Equiv.symm_apply_apply]
      _ ≤ ∑ a, x/(2*μ)*z a*1 := sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (h.load a) (mul_nonneg ht.le (h.cost a))
      _ = x/(2*μ)*∑ a, z a := by rw [mul_sum]; exact sum_congr rfl fun a _ => mul_one _
      _ ≤ _ := mul_le_mul_of_nonneg_left h.budget ht.le
  have h2 : 1/(2*(x/(2*μ))*((r:ℝ)+1)) = x/2 := by
    have : x^2*((r:ℝ)+1) = 2*μ := by rw [hx2]; field_simp
    rw [div_eq_div_iff (by positivity) two_ne_zero]
    field_simp
    linarith
  calc _ ≤ ∑ v, (∑ i, x/(2*μ)*z (P v i)*later (s v) i+1/(2*(x/(2*μ))*((r:ℝ)+1))) :=
        sum_le_sum fun v _ => h.after_list ht r v
    _ = ∑ v, ∑ i, x/(2*μ)*z (P v i)*later (s v) i+N*(x/2) := by
        rw [sum_add_distrib,h2]; simp
    _ ≤ x/(2*μ)*(μ*N)+N*(x/2) := by gcongr
    _ = _ := by field_simp; ring

/-- Amounts rounded down to multiples of 1/K on the first r positions. -/
def rounded (r K : ℕ) (f : Fin k → ℝ) : Fin k → ℝ := fun i =>
  if r ≤ i.val then 0 else (⌊K*f i⌋₊:ℝ)/K

theorem rounded_le {r K : ℕ} (hK : 0 < K) {f : Fin k → ℝ} (h : ∀ i, 0 ≤ f i) (i : Fin k) :
    rounded r K f i ≤ f i := by
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  unfold rounded; split
  · exact h i
  · rw [div_le_iff₀ hK',mul_comm]; exact Nat.floor_le (mul_nonneg (h i) hK'.le)

theorem rounded_loss {r K : ℕ} (hK : 0 < K) (f : Fin k → ℝ) :
    gain f ≤ gain (rounded r K f)+gain (after r f)+H r/K := by
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have h1 : ∑ i : Fin k, (if i.val < r then 1/(((i.val:ℝ)+1)*K) else 0) ≤ H r/K := by
    calc _ = ∑ i ∈ range k, if i < r then 1/(((i:ℝ)+1)*K) else 0 :=
          (sum_range fun i => if i < r then 1/(((i:ℝ)+1)*(K:ℝ)) else 0).symm
      _ = ∑ i ∈ (range k).filter (· < r), 1/(((i:ℝ)+1)*K) := (sum_filter _ _).symm
      _ ≤ ∑ i ∈ range r, 1/(((i:ℝ)+1)*K) := by
        refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => by positivity
        exact mem_range.mpr (mem_filter.mp hi).2
      _ = _ := by
        unfold H; rw [sum_div]
        exact sum_congr rfl fun i _ => by rw [div_div]
  refine le_trans ?_ (add_le_add le_rfl h1)
  unfold gain
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold rounded after
  rcases lt_or_ge i.val r with h | h
  · rw [if_neg (not_le.mpr h),if_neg (not_le.mpr h),if_pos h,zero_div,add_zero]
    have h2 := (Nat.lt_floor_add_one (K*f i)).le
    have h3 : f i ≤ (⌊K*f i⌋₊:ℝ)/K+1/K := by
      rw [← add_div,le_div_iff₀ hK']; linarith
    calc f i/((i.val:ℝ)+1) ≤ ((⌊K*f i⌋₊:ℝ)/K+1/K)/((i.val:ℝ)+1) := by gcongr
      _ = _ := by rw [add_div]; congr 1; rw [div_div,mul_comm]
  · rw [if_pos h,if_pos h,if_neg (not_lt.mpr h)]; simp

/-- The error of the finite programs. -/
theorem coarse_error (hμ : 0 < μ) (r : ℕ) {K : ℕ} (hK : 0 < K) :
    0 ≤ share μ-coarseShare r K μ ∧
      share μ-coarseShare r K μ ≤ √(2*μ/(r+1))+H r/K := by
  refine ⟨sub_nonneg.mpr (coarse_le hμ.le),?_⟩
  rw [sub_le_iff_le_add]
  refine csSup_le ⟨_,returns_zero hμ.le⟩ ?_
  rintro _ ⟨k,N,P,z,s,hN,h,rfl⟩
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hfit : Fits μ P z fun v => rounded r K (s v) := by
    refine ⟨fun v i => ?_,fun v i => (rounded_le hK (h.low v) i).trans (h.high v i),h.cost,
      fun a => (sum_le_sum fun v _ => later_mono (rounded_le hK (h.low v)) _).trans (h.load a),
      h.budget⟩
    unfold rounded; split
    · exact le_rfl
    · positivity
  have hmem : (∑ v, gain (rounded r K (s v)))/N ∈ coarse r K μ := by
    refine ⟨k,N,P,z,_,hN,hfit,fun v i hi => ?_,fun v i => ?_,rfl⟩
    · unfold rounded; rw [if_pos hi]
    · unfold rounded; split
      · exact ⟨0,by simp⟩
      · exact ⟨_,rfl⟩
  have h1 : (∑ v, gain (rounded r K (s v)))/N ≤ coarseShare r K μ :=
    le_csSup ((returns_bounded μ).mono (coarse_returns r K μ)) hmem
  rw [div_le_iff₀ hN'] at h1 ⊢
  calc ∑ v, gain (s v) ≤ ∑ v, (gain (rounded r K (s v))+gain (after r (s v))+H r/K) :=
        sum_le_sum fun v _ => rounded_loss hK (s v)
    _ = ∑ v, gain (rounded r K (s v))+∑ v, gain (after r (s v))+N*(H r/K) := by
        rw [sum_add_distrib,sum_add_distrib]; simp
    _ ≤ coarseShare r K μ*N+√(2*μ/(r+1))*N+N*(H r/K) := by
        gcongr; exact h.after_mean hμ r
    _ = _ := by ring

#print axioms JointRanks.Templates.coarse_error
end JointRanks.Templates
