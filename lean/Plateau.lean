import ListStrict

/-! Where the limit function reaches one. Private first names and larger groups for later
ranks give load one everywhere with budget below 0.8388. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real Filter Topology JointRanks.Reading JointRanks.Rankings

section
variable (c : ℕ → ℕ) (r : ℕ)

/-- The load of one occurrence at rank j+1 when each name there occurs c j times. -/
def height (j : ℕ) : ℝ := if j < r then 1/(c j:ℝ) else 0
def amount (j : ℕ) : ℝ := ((j:ℝ)+1)*(height c r j-height c r (j+1))
/-- The budget per list. -/
def bill (c : ℕ → ℕ) (r : ℕ) : ℝ := ∑ j ∈ range r, amount c r j*height c r j

variable {c r}

theorem height_sum {i : ℕ} (hi : i ≤ r) :
    ∑ j ∈ Ico i r, amount c r j/((j:ℝ)+1) = height c r i := by
  have h (s : ℕ) (hs : i ≤ s) : ∑ j ∈ Ico i s, amount c r j/((j:ℝ)+1) =
      height c r i-height c r s := by
    induction s, hs using Nat.le_induction with
    | base => simp
    | succ s hs ih =>
      rw [sum_Ico_succ_top hs,ih,amount,mul_div_cancel_left₀ _ (by positivity)]
      ring
  rw [h r hi]
  simp [height]

theorem fiber_card {q N a : ℕ} (hq : 0 < q) (ha : (a+1)*q ≤ N) :
    ((univ : Finset (Fin N)).filter fun v => v.val/q = a).card = q := by
  have h1 : ((univ : Finset (Fin N)).filter fun v => v.val/q = a).map Fin.valEmbedding =
      Ico (a*q) ((a+1)*q) := by
    ext n
    simp only [Finset.mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply,Finset.mem_Ico]
    constructor
    · rintro ⟨v,h,rfl⟩
      rw [Nat.div_eq_iff hq] at h
      have : (a+1)*q = a*q+q := by ring
      omega
    · rintro ⟨h2,h3⟩
      refine ⟨⟨n,h3.trans_le ha⟩,?_,rfl⟩
      have : (a+1)*q = a*q+q := by ring
      change n/q = a
      rw [Nat.div_eq_iff hq]; omega
  rw [← card_map Fin.valEmbedding,h1,Nat.card_Ico]
  have : (a+1)*q = a*q+q := by ring
  omega

/-- Groups of growing size attain return one. -/
theorem groups_share (hr : 0 < r) (h0 : c 0 = 1) (hc : ∀ j, 0 < c j)
    (hinc : ∀ j, c j ≤ c (j+1)) : share (bill c r) = 1 := by
  classical
  have hh (j) : 0 ≤ height c r j := by unfold height; split <;> positivity
  have hstep (j) : height c r (j+1) ≤ height c r j := by
    have h1 : (0:ℝ) < c j := Nat.cast_pos.mpr (hc j)
    by_cases h2 : j+1 < r
    · rw [height,height,if_pos h2,if_pos (by omega)]
      exact one_div_le_one_div_of_le h1 (Nat.cast_le.mpr (hinc j))
    · rw [height,if_neg h2]; exact hh j
  have hamt (j) : 0 ≤ amount c r j := mul_nonneg (by positivity) (sub_nonneg.mpr (hstep j))
  have hbill : 0 ≤ bill c r := sum_nonneg fun j _ => mul_nonneg (hamt j) (hh j)
  refine le_antisymm (share_one hbill) ?_
  set N := ∏ j ∈ range r, c j with hNd
  have hN : 0 < N := prod_pos fun j _ => hc j
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hdvd (j : Fin r) : c j ∣ N := dvd_prod_of_mem _ (mem_range.mpr j.isLt)
  let a (v : Fin N) : Fin r ↪ Fin r × Fin N :=
    ⟨fun j => (j,⟨v.val/c j,(Nat.div_le_self _ _).trans_lt v.isLt⟩),fun j j' h => (Prod.ext_iff.mp h).1⟩
  let z (b : Fin r × Fin N) : ℝ := if b.2.val < N/c b.1 then amount c r b.1 else 0
  have hlater (i : Fin r) : later (fun j : Fin r => amount c r j) i = height c r i := by
    rw [← height_sum i.isLt.le,later_pad,← sum_filter]
    have : (range r).filter (fun j => i.val ≤ j) = Ico i.val r := by
      ext j; simp only [mem_filter,mem_range,mem_Ico]; omega
    rw [this]
    refine sum_congr rfl fun j hj => ?_
    rw [pad,dif_pos (mem_Ico.mp hj).2]
  have hgain : Rankings.gain (fun j : Fin r => amount c r j) = 1 := by
    rw [gain_first _ hr,hlater]
    simp [height,hr,h0]
  have h := lists_share (μ:=bill c r) hN a z (fun _ j => amount c r j) (fun _ j => hamt j)
    (fun v j => ?_) (fun b => ?_) (fun b => ?_) ?_
  · refine le_trans (le_of_eq ?_) h
    simp only [hgain]
    simp [hN'.ne']
  · have : v.val/c j < N/c j := Nat.div_lt_div_of_lt_of_dvd (hdvd j) v.isLt
    change amount c r j ≤ if v.val/c j < N/c j then amount c r j else 0
    rw [if_pos this]
  · simp only [z]; split
    · exact hamt _
    · exact le_rfl
  · obtain ⟨j,q⟩ := b
    have h1 (v : Fin N) : ∑ i, (if a v i = (j,q) then later (fun j : Fin r => amount c r j) i else 0) =
        if v.val/c j = q.val then height c r j else 0 := by
      rw [sum_eq_single j]
      · have h2 : a v j = (j,q) ↔ v.val/c j = q.val := by
          change (j,(⟨v.val/c j,_⟩ : Fin N)) = (j,q) ↔ _
          rw [Prod.mk.injEq]
          simp [Fin.ext_iff]
        simp only [h2,hlater]
      · intro i _ hi
        rw [if_neg]
        intro h2
        exact hi (Prod.ext_iff.mp h2).1
      · simp
    simp only [h1]
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    have hp : (0:ℝ) < c j := Nat.cast_pos.mpr (hc j)
    have h2 : height c r j = 1/(c j:ℝ) := by rw [height,if_pos j.isLt]
    rw [h2,mul_one_div,div_le_one hp]
    by_cases h3 : (q.val+1)*c j ≤ N
    · rw [fiber_card (hc j) h3]
    · rw [filter_eq_empty_iff.mpr]
      · simp
      intro v _ h4
      have h5 : v.val/c j < N/c j := Nat.div_lt_div_of_lt_of_dvd (hdvd j) v.isLt
      rw [h4] at h5
      exact h3 ((Nat.mul_le_mul_right _ h5).trans (Nat.div_mul_le_self _ _))
  · rw [Fintype.sum_prod_type]
    simp only [z]
    have h1 (j : Fin r) : ∑ q : Fin N, (if q.val < N/c j then amount c r j else 0) =
        N*(amount c r j*height c r j) := by
      rw [← sum_filter,sum_const,Fin.card_filter_val_lt,min_eq_right (Nat.div_le_self _ _),
        nsmul_eq_mul,Nat.cast_div (hdvd j) (Nat.cast_ne_zero.mpr (hc j).ne'),height,if_pos j.isLt]
      ring
    simp only [h1]
    rw [← mul_sum,bill,sum_range,mul_comm]

end

/-- The multiplicities used in the paper. -/
def sizes (j : ℕ) : ℕ := ([1,3,7,13,23,38,59,90,134,199,300] : List ℕ).getD j (300+j)

theorem bill_sizes : 0.838796 < bill sizes 11 ∧ bill sizes 11 < 0.838797 := by
  unfold bill
  simp only [sum_range_succ,sum_range_zero,amount,height,sizes]
  norm_num

theorem sizes_share : share (bill sizes 11) = 1 := by
  have hbig (j : ℕ) (h : 11 ≤ j) : sizes j = 300+j := by
    unfold sizes
    rw [List.getD_eq_default]
    simpa using h
  refine groups_share (by norm_num) rfl (fun j => ?_) fun j => ?_
  · rcases lt_or_ge j 11 with h | h
    · interval_cases j <;> decide
    · rw [hbig j h]; omega
  · rcases lt_or_ge j 11 with h | h
    · interval_cases j <;> decide
    · rw [hbig j h,hbig (j+1) (by omega)]; omega

/-- The point written μ_* in the paper. -/
def edge : ℝ := sInf {μ | 0 < μ ∧ share μ = 1}

theorem ones_above {μ : ℝ} (h0 : 0 < μ) (h : share μ = 1) : 1/(4*V 0) < μ := by
  have hC := value_pos
  have h1 := share_lt h0
  rw [h] at h1
  rw [div_lt_iff₀ (by positivity)]
  have h2 : (1/2)^2 < V 0*μ := by
    rw [← lt_sqrt (by norm_num)]; linarith
  nlinarith

theorem edge_below : BddBelow {μ | 0 < μ ∧ share μ = 1} := ⟨0,fun _ h => h.1.le⟩

theorem edge_mem : bill sizes 11 ∈ {μ | 0 < μ ∧ share μ = 1} :=
  ⟨by linarith [bill_sizes.1],sizes_share⟩

theorem edge_pos : 0 < edge := by
  have hC := value_pos
  exact lt_of_lt_of_le (show 0 < 1/(4*V 0) by positivity)
    (le_csInf ⟨_,edge_mem⟩ fun μ h => (ones_above h.1 h.2).le)

theorem edge_attains : share edge = 1 := by
  by_contra hne
  have h1 := lt_of_le_of_ne (share_one edge_pos.le) hne
  obtain ⟨ε,hε,hnear⟩ := Metric.eventually_nhds_iff.mp
    ((share_continuous edge_pos).eventually_lt_const h1)
  have h2 : edge+ε/2 ≤ edge := by
    refine le_csInf ⟨_,edge_mem⟩ fun μ h => ?_
    by_contra hc
    push Not at hc
    have h3 : edge ≤ μ := csInf_le edge_below h
    have h4 := hnear (y:=μ) (by
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h3)]; linarith)
    rw [h.2] at h4
    exact lt_irrefl _ h4
  linarith

/-- 𝓗 equals one exactly from the edge on. -/
theorem share_eq_one {μ : ℝ} (h0 : 0 < μ) : share μ = 1 ↔ edge ≤ μ := by
  constructor
  · exact fun h => csInf_le edge_below ⟨h0,h⟩
  · intro h
    refine le_antisymm (share_one h0.le) ?_
    rw [← edge_attains]
    exact share_mono edge_pos.le h

theorem edge_bounds : 1/(4*V 0) < edge ∧ edge < 0.8388 := by
  refine ⟨ones_above edge_pos edge_attains,(csInf_le edge_below edge_mem).trans_lt ?_⟩
  linarith [bill_sizes.2]

#print axioms JointRanks.Templates.share_eq_one
#print axioms JointRanks.Templates.edge_bounds
end JointRanks.Templates
