import RankingBound

/-! The lower constant for complete rankings. Finite lists nearly attain V 0,
and the matching elections work for every reading procedure. -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real Filter Topology JointRanks.Reading

theorem list_score (xs : List ℝ) (j : ℕ) (z : ℝ) :
    score 0 j z xs = ∑ i : Fin xs.length,
      xs.get i * (z - ∑ l : Fin xs.length, if l ≤ i then xs.get l else 0)/((j:ℝ)+i.val) := by
  induction xs generalizing j z with
  | nil => simp [score]
  | cons x xs ih =>
    rw [score,ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    congr 1
    · rw [Fin.sum_univ_succ]
      simp
    · refine sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ]
      simp only [List.get_eq_getElem,Fin.val_succ,List.getElem_cons_succ,Fin.succ_le_succ_iff,
        Fin.val_zero,List.getElem_cons_zero,Fin.zero_le,if_true]
      push_cast
      rw [show (j:ℝ)+1+i.val = j+(i.val+1) by ring]
      congr 2
      ring

variable {r : ℕ} (x : Fin r → ℝ)

/-- Utility collected from place i on. -/
def later (i : Fin r) : ℝ := ∑ j : Fin r, if i ≤ j then x j/((j.val:ℝ)+1) else 0

def gain : ℝ := ∑ i, x i/((i.val:ℝ)+1)
def cost : ℝ := ∑ i, x i * later x i

theorem gain_cost : ∑ i : Fin r, x i * (1 - ∑ l : Fin r, if l ≤ i then x l else 0)/((1:ℕ)+(i.val:ℝ)) =
    gain x - cost x := by
  unfold gain cost later
  have h : ∑ i, x i * ∑ j : Fin r, (if i ≤ j then x j/((j.val:ℝ)+1) else 0) =
      ∑ j : Fin r, x j/((j.val:ℝ)+1) * ∑ i, if i ≤ j then x i else 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    split <;> ring
  rw [h,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [add_comm (1:ℝ)]
  ring

variable {x}

theorem later_nonneg (hx : ∀ i, 0 ≤ x i) (i : Fin r) : 0 ≤ later x i :=
  sum_nonneg fun j _ => by split; exacts [div_nonneg (hx j) (by positivity),le_rfl]

theorem cost_pos (hx : ∀ i, 0 ≤ x i) (h : 0 < gain x) : 0 < cost x := by
  obtain ⟨i,_,hi⟩ := exists_lt_of_sum_lt (s:=univ) (f:=fun _ : Fin r => (0:ℝ))
    (g:=fun i => x i/((i.val:ℝ)+1)) (by simpa [gain] using h)
  have h1 : 0 < x i := by
    rcases (hx i).eq_or_lt with h0 | h0
    · rw [← h0] at hi; simp at hi
    · exact h0
  have h2 : 0 < later x i := by
    refine lt_of_lt_of_le hi ?_
    refine le_trans (by rw [if_pos le_rfl]) (single_le_sum
      (f:=fun j : Fin r => if i ≤ j then x j/((j.val:ℝ)+1) else 0) (fun j _ => ?_) (mem_univ i))
    split; exacts [div_nonneg (hx j) (by positivity),le_rfl]
  exact lt_of_lt_of_le (mul_pos h1 h2) (single_le_sum (f:=fun i => x i * later x i)
    (fun j _ => mul_nonneg (hx j) (later_nonneg hx j)) (mem_univ i))

/-- One finite list gives a bound for every rule and every large m. -/
theorem list_bound (hx : ∀ i, 0 ≤ x i) (hs : ∑ i, x i ≤ 1) (hg : 0 < gain x) {B : ℝ}
    (hB : √(cost x) < B) :
    ∀ᶠ m : ℕ in atTop, ∀ G ∈ fullFactors m, gain x/B*√m ≤ G := by
  have hQ := cost_pos hx hg
  set q := √(cost x) with hq
  have hq0 : 0 < q := sqrt_pos.mpr hQ
  have hqq : q*q = cost x := mul_self_sqrt hQ.le
  set c := (∑ i, later x i)/q with hc
  have hc0 : 0 ≤ c := div_nonneg (sum_nonneg fun i _ => later_nonneg hx i) hq0.le
  let a (t : ℝ) : ℝ := (q+t)/(1-c*t)
  have ht : Tendsto (fun m : ℕ => 1/√(m:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hca : ContinuousAt a 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
  have ha0 : a 0 = q := by simp [a]
  have E1 : ∀ᶠ t in 𝓝 (0:ℝ), a t < B := hca.eventually_lt_const (by rwa [ha0])
  have E2 : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < later x i → q + a t*t*q/later x i < B := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : 0 < later x i
    · have h1 : ContinuousAt (fun t => q + a t*t*q/later x i) 0 := by
        have h2 : ContinuousAt (fun t : ℝ => a t*t) 0 := hca.mul continuousAt_id
        exact continuousAt_const.add ((h2.mul continuousAt_const).div_const _)
      filter_upwards [h1.eventually_lt_const (show q + a 0*0*q/later x i < B by simpa using hB)]
        with t h _ using h
    · exact Eventually.of_forall fun t h => absurd h hi
  have E3 : ∀ᶠ t in 𝓝 (0:ℝ), c*t + r*t^2 < 1 := by
    have h1 : ContinuousAt (fun t : ℝ => c*t + r*t^2) 0 := by fun_prop
    exact h1.eventually_lt_const (by simp)
  filter_upwards [ht.eventually E1,ht.eventually E2,ht.eventually E3,eventually_gt_atTop 0]
    with m e1 e2 e3 hm G hG
  set s := √(m:ℝ) with hs'
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs0 : 0 < s := sqrt_pos.mpr hm'
  have hss : s*s = m := mul_self_sqrt hm'.le
  have hB0 : 0 < B := hq0.trans hB
  let k (i : Fin r) : ℕ := ⌊s/q*later x i⌋₊ + 1
  have hk (i) : 0 < k i := Nat.succ_pos _
  have hk1 (i) : s/q*later x i ≤ k i := by
    have := Nat.lt_floor_add_one (s/q*later x i)
    simp only [k]; push_cast; exact this.le
  have hk2 (i) : (k i:ℝ) ≤ s/q*later x i + 1 := by
    have := Nat.floor_le (mul_nonneg (div_nonneg hs0.le hq0.le) (later_nonneg hx i))
    simp only [k]; push_cast; linarith
  have hks : (∑ i, k i:ℝ) ≤ c*s + r := by
    refine (sum_le_sum fun i _ => hk2 i).trans_eq ?_
    rw [sum_add_distrib,← mul_sum]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [hc]; ring
  have e3' : c*s + r < m := by
    have h1 : c*(1/s) + r*(1/s)^2 = (c*s + r)/m := by rw [← hss]; field_simp
    rw [h1,div_lt_one hm'] at e3
    exact e3
  have hsum : ∑ i, k i < m := by
    have : ((∑ i, k i:ℕ):ℝ) < m := by push_cast; linarith
    exact_mod_cast this
  let f := m - ∑ i, k i
  have hf : 0 < f := Nat.sub_pos_of_lt hsum
  have hcard : Fintype.card (Name k f) = m := by
    simp only [Name,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,f]
    omega
  let e : Name k f ≃ Fin m := Fintype.equivFinOfCardEq hcard
  have hden : m - c*s ≤ ((r+f:ℕ):ℝ) := by
    have : ((f:ℕ):ℝ) = m - ((∑ i, k i:ℕ):ℝ) := Nat.cast_sub hsum.le
    push_cast at this ⊢
    linarith
  have hct : 0 < 1 - c*(1/s) := by
    have : 0 ≤ (r:ℝ)*(1/s)^2 := by positivity
    linarith
  have hden0 : 0 < m - c*s := by
    have : m - c*s = s*s*(1 - c*(1/s)) := by rw [← hss]; field_simp
    rw [this]; positivity
  have hM : (∑ i, k i*x i) ≤ s*q + 1 := by
    calc _ ≤ ∑ i, (s/q*(x i*later x i) + x i) := sum_le_sum fun i _ => by
          have := mul_le_mul_of_nonneg_right (hk2 i) (hx i)
          linarith
      _ = s/q*cost x + ∑ i, x i := by rw [sum_add_distrib,← mul_sum]; rfl
      _ ≤ _ := by
          rw [← hqq]
          have : s/q*(q*q) = s*q := by field_simp
          linarith
  set A := (∑ i, k i*x i)/((r+f:ℕ):ℝ) with hA
  have hA0 : 0 ≤ A := div_nonneg (sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hx i))
    (Nat.cast_nonneg _)
  have hA1 : A ≤ a (1/s)*(1/s) := by
    have h1 : a (1/s)*(1/s) = (s*q+1)/(m-c*s) := by
      have h2 : m - c*s = s*s*(1 - c*(1/s)) := by rw [← hss]; field_simp
      have h3 : q + 1/s = (s*q+1)/s := by field_simp
      simp only [a]
      rw [h2,h3]
      field_simp
    rw [h1]
    exact div_le_div₀ (by positivity) hM hden0 hden
  have hW : ∀ c : Name k f, (∑ g : Voter k, ∑ b : Σ i, Fin (k i), x b.1 * rivalWorth b g c) ≤
      B/s * Fintype.card (Voter k) := by
    refine column_bound hf hk hx ?_ fun i => ?_
    · refine hA1.trans ?_
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right e1.le hs0.le
    · change (later x i + A)/k i ≤ B/s
      have hki : (0:ℝ) < k i := Nat.cast_pos.mpr (hk i)
      rcases (later_nonneg hx i).eq_or_lt with h | h
      · rw [← h,zero_add]
        refine (div_le_self hA0 (by exact_mod_cast hk i)).trans (hA1.trans ?_)
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right e1.le hs0.le
      · have h1 : 0 < s/q*later x i := by positivity
        calc _ ≤ (later x i + a (1/s)*(1/s))/(s/q*later x i) :=
              div_le_div₀ (add_nonneg h.le (hA0.trans hA1)) (by linarith) h1 (hk1 i)
          _ = (q + a (1/s)*(1/s)*q/later x i)/s := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_right (e2 i h).le hs0.le
  have h := full_bound hf hk e hG hx hW
  change gain x ≤ _ at h
  calc gain x/B*s = gain x/(B/s) := by field_simp
    _ ≤ _ := (div_le_iff₀ (div_pos hB0 hs0)).mpr h

theorem value_pos : 0 < V 0 := by
  refine lt_of_lt_of_le ?_ (zero_bracket 1 one_pos).1
  norm_num [backward,step]

/-- No rule beats 2√(V(0)m), even when it knows every ranking. -/
theorem known_lower {C : ℝ} (hC0 : 0 < C) (hC : C < V 0) :
    ∀ᶠ m : ℕ in atTop, ∀ G ∈ fullFactors m, 2*√(C*m) ≤ G := by
  obtain ⟨_,⟨xs,hf,rfl⟩,hw⟩ := exists_lt_of_lt_csSup (s:=attainable 0) ⟨_,contains 0 1⟩ hC
  rw [list_score] at hw
  set x : Fin xs.length → ℝ := xs.get
  have hx (i) : 0 ≤ x i := hf.1 _ (List.get_mem xs i)
  have hs : ∑ i, x i ≤ 1 := by
    have : ∑ i, x i = xs.sum := by
      conv_rhs => rw [← List.ofFn_get xs,List.sum_ofFn]
    rw [this]; exact hf.2
  rw [gain_cost x] at hw
  have hc0 : 0 ≤ cost x := sum_nonneg fun i _ => mul_nonneg (hx i) (later_nonneg hx i)
  have hg : 0 < gain x := by linarith
  have hQ := cost_pos hx hg
  have hq := mul_self_sqrt hQ.le
  have hr := mul_self_sqrt hC0.le
  have hq0 := sqrt_pos.mpr hQ
  have hr0 := sqrt_pos.mpr hC0
  have hB : √(cost x) < gain x/(2*√C) := by
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_pow_lt_pow_left₀ 2 hg.le ?_
    have h1 : (√(cost x)*(2*√C))^2 = 4*(cost x*C) := by
      calc _ = 4*((√(cost x)*√(cost x))*(√C*√C)) := by ring
        _ = _ := by rw [hq,hr]
    rw [h1]
    nlinarith [sq_nonneg (gain x-2*cost x),mul_lt_mul_of_pos_left hw hQ]
  filter_upwards [list_bound hx hs hg hB] with m h G hG
  refine le_trans (le_of_eq ?_) (h G hG)
  rw [sqrt_mul hC0.le]
  field_simp

/-- The bound holds with complete rankings and any number of draws. -/
theorem full_lower {C : ℝ} (hC0 : 0 < C) (hC : C < V 0) :
    ∀ᶠ m : ℕ in atTop, ∀ T (limit : Asked T m → Prop), limit (fun _ => ∅) →
      2*√(C*m) ≤ distortion T m limit := by
  filter_upwards [known_lower hC0 hC,eventually_gt_atTop 0] with m h hm T limit h0
  exact le_csInf ⟨_,uniform_factor hm h0⟩ fun G hG => h G (draws_full hG)

/-- The bound holds for every kind of exact counts. -/
theorem data_lower {C : ℝ} (hC0 : 0 < C) (hC : C < V 0) :
    ∀ᶠ m : ℕ in atTop, ∀ K : Set (Ballot m → ℤ), 2*√(C*m) ≤ dataCost K := by
  filter_upwards [known_lower hC0 hC,eventually_gt_atTop 0] with m h hm K
  exact le_csInf ⟨_,data_nonempty hm K⟩ fun G hG => h G (data_full K hG)

#print axioms JointRanks.Rankings.list_bound
#print axioms JointRanks.Rankings.full_lower
#print axioms JointRanks.Rankings.data_lower
end JointRanks.Rankings
