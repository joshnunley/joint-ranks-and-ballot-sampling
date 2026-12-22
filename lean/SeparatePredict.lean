import SeparateSize

/-! On an electorate with cost close to 2√(Cm) the tables predict the ordered list of the
first d+1 names with overlap about 1/b, where b^(d-1) is the size of a typical class. -/
noncomputable section
namespace JointRanks.Predict
open Finset Real Filter Topology JointRanks.Reading JointRanks.Rankings JointRanks.Stationary
open JointRanks.Templates (solo rigidity count)
variable {m n d q : ℕ}

/-- The size of the class of a typical favorite when the cost is almost largest. -/
def typical (m n : ℕ) : ℝ := n/(2*√(V 0*m))

/-- The size of the alphabet at which prediction becomes hard. -/
def letters (m n d : ℕ) : ℝ := typical m n^(1/((d:ℝ)-1))

theorem typical_pos (hn : 0 < n) (hm : 0 < m) : 0 < typical m n := by
  have := value_pos
  have : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have : (0:ℝ) < m := Nat.cast_pos.mpr hm
  unfold typical
  positivity

theorem typical_gap (hn : 0 < n) (hm : 0 < m) : gap 0/(n*√(V 0/m)) = 1/typical m n := by
  have hC := value_pos
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨h1,-,h2,-⟩ := JointRanks.Templates.solo_scale hn hm
  have h3 : 0 < √(V 0*m) := sqrt_pos.mpr (by positivity)
  have h4 : 0 < √(V 0/m) := sqrt_pos.mpr (by positivity)
  rw [gap_zero,typical,one_div_div,div_eq_div_iff h1.ne' hn'.ne']
  linarith

/-- The guaranteed overlap from the favorite classes. -/
theorem split_classes [NeZero m] (hn : 0 < n) (h2 : 2 ≤ d) (hk : d+1 ≤ m) (R : Fin n → Ballot m)
    {G : Finset (Fin n)} {w : ℝ} (_hw : 0 ≤ w) (hw1 : w ≤ 1)
    (h : ∀ v ∈ G, 2^(d-1) ≤ fans R (R v 0) → w ≤ (fans R (R v 0):ℝ)^(-(1/((d:ℝ)-1)))) :
    G.card/(n:ℝ)*w ≤ overlap (split hk d R) (freq (top hk R)) := by
  classical
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  refine le_trans ?_ (split_overlap hk h2 (by omega) R)
  let ψ (a : Fin m) : ℝ := if fans R a < 2^(d-1) then 1 else
    (fans R a:ℝ)^(-((((d+1:ℕ):ℝ)-d)/((d:ℝ)-1)))
  have hψ (a) : 0 ≤ ψ a := by simp only [ψ]; split <;> positivity
  have h1 : ∑ a, (fans R a:ℝ)/n*ψ a = (∑ v, ψ (R v 0))/n := by
    rw [sum_div,← sum_fiberwise univ fun v => R v 0]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2],sum_const,nsmul_eq_mul]
    unfold fans
    ring
  change _ ≤ ∑ a, (fans R a:ℝ)/n*ψ a
  rw [h1,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hn']
  calc (G.card:ℝ)*w = ∑ _v ∈ G, w := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ G, ψ (R v 0) := by
        refine sum_le_sum fun v hv => ?_
        simp only [ψ]
        split
        · exact hw1
        · rename_i h3
          have h4 : (((d+1:ℕ):ℝ)-d)/((d:ℝ)-1) = 1/((d:ℝ)-1) := by push_cast; ring_nf
          rw [h4]
          exact h v hv (not_lt.mp h3)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ G) fun v _ _ => hψ _

/-- On almost extreme electorates the prediction has overlap at least (1-ε)/b, and overlap at
least 1-ε when the typical class is smaller than 2^(d-1). -/
theorem extreme_predict {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ δ > 0, ∀ m n d : ℕ, ∀ _ : NeZero m,
    0 < n → 2 ≤ d → ∀ hk : d+1 ≤ m, ∀ R : Fin n → Ballot m, (1-δ)*(2*√(V 0*m)) ≤ solo R →
      (1-ε)/letters m n d ≤ overlap (split hk d R) (freq (top hk R)) ∧
      ((1+ε)*typical m n < 2^(d-1) → 1-ε ≤ overlap (split hk d R) (freq (top hk R))) := by
  classical
  have hε2 : 0 < ε/2 := half_pos hε
  obtain ⟨δ,hδ,hrig⟩ := rigidity hε2 (by linarith) 1
  refine ⟨δ,hδ,fun m n d _ hn h2 hk R hR => ?_⟩
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm : 0 < m := by omega
  have ht := typical_pos (m:=m) hn hm
  obtain ⟨-,G,hG,hcount,-⟩ := hrig m n hn hm R hR
  have hd1 : (1:ℝ) ≤ (d:ℝ)-1 := by have : (2:ℝ) ≤ d := by exact_mod_cast h2
                                   linarith
  have hclass (v) (hv : v ∈ G) : (fans R (R v 0):ℝ) ≤ (1+ε/2)*typical m n := by
    have h3 := hcount v hv 0 (by simp)
    change |(fans R (R v 0):ℝ)*(gap 0/(n*√(V 0/m)))-1| ≤ ε/2 at h3
    rw [typical_gap hn hm,mul_one_div] at h3
    have h4 := (abs_le.mp h3).2
    rw [← div_le_iff₀ ht]; linarith
  have hGn : 1-ε/2 ≤ G.card/(n:ℝ) := by rw [le_div_iff₀ hn']; exact hG
  constructor
  · have hb : 0 < letters m n d := rpow_pos_of_pos ht _
    have he : 0 ≤ 1/((d:ℝ)-1) := by positivity
    have he1 : 1/((d:ℝ)-1) ≤ 1 := by rw [div_le_one (by linarith)]; exact hd1
    by_cases hsmall : (1+ε/2)*typical m n < 1
    · exfalso
      have hGpos : 0 < G.card := by
        have : (0:ℝ) < G.card := lt_of_lt_of_le (mul_pos (by linarith) hn') hG
        exact_mod_cast this
      obtain ⟨v,hv⟩ := card_pos.mp hGpos
      have h3 : 1 ≤ fans R (R v 0) := card_pos.mpr ⟨v,by simp⟩
      have h4 : (1:ℝ) ≤ fans R (R v 0) := by exact_mod_cast h3
      linarith [hclass v hv]
    push Not at hsmall
    obtain ⟨w,hw⟩ : ∃ w, w = ((1+ε/2)*typical m n)^(-(1/((d:ℝ)-1))) := ⟨_,rfl⟩
    have hw0 : 0 < w := by rw [hw]; positivity
    have h3 := split_classes hn h2 hk R (G:=G) hw0.le
      (by rw [hw]; exact rpow_le_one_of_one_le_of_nonpos hsmall (by linarith)) fun v hv h4 => by
        have h5 : (0:ℝ) < fans R (R v 0) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) h4)
        rw [hw]
        exact rpow_le_rpow_of_nonpos h5 (hclass v hv) (by linarith)
    refine le_trans ?_ h3
    have h4 : 1/((1+ε/2)*letters m n d) ≤ w := by
      rw [hw,rpow_neg (by positivity),← one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [mul_rpow (by linarith) ht.le]
      refine mul_le_mul_of_nonneg_right ?_ hb.le
      calc _ ≤ (1+ε/2)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by linarith) he1
        _ = _ := rpow_one _
    calc (1-ε)/letters m n d ≤ (1-ε/2)*(1/((1+ε/2)*letters m n d)) := by
          rw [mul_one_div,div_le_div_iff₀ hb (by positivity)]
          have h5 : (1-ε)*(1+ε/2) ≤ 1-ε/2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h5 hb.le]
      _ ≤ _ := mul_le_mul hGn h4 (by positivity) (by positivity)
  · intro h3
    have h4 := split_classes hn h2 hk R (G:=G) zero_le_one le_rfl fun v hv h4 => by
      exfalso
      have h5 : ((2^(d-1):ℕ):ℝ) ≤ fans R (R v 0) := Nat.cast_le.mpr h4
      push_cast at h5
      have h6 : (1+ε/2)*typical m n ≤ (1+ε)*typical m n :=
        mul_le_mul_of_nonneg_right (by linarith) ht.le
      linarith [hclass v hv]
    rw [mul_one] at h4
    linarith

/-- The law of the unordered names is the image of the law of the ordered ones. -/
theorem sets_map (hk : d ≤ m) (P : Fin n → Ballot m) (T : Finset (Fin m)) :
    sets hk P T = ∑ x : Fin d → Fin m with univ.image x = T, freq (top hk P) x := by
  classical
  unfold sets freq
  rw [← sum_div,Fintype.card_fin,← Nat.cast_sum]
  congr 2
  unfold exact
  rw [← card_biUnion]
  · refine congrArg card (Finset.ext fun v => ?_)
    simp only [mem_biUnion,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨top hk P v,h,rfl⟩,fun ⟨x,h1,h2⟩ => by rw [← h1,← h2]; rfl⟩
  · intro x _ y _ hxy
    rw [Function.onFun,disjoint_left]
    intro v h1 h2
    exact hxy ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)

/-- A mixture of predictions is at least as good as the mean of their overlaps. -/
theorem overlap_mix {X Ξ : Type} [Fintype X] [Fintype Ξ] {κ : Ξ → ℝ} (hκ : ∀ ξ, 0 ≤ κ ξ)
    (hs : ∑ ξ, κ ξ = 1) (p : Ξ → X → ℝ) (r : X → ℝ) :
    ∑ ξ, κ ξ*overlap (p ξ) r ≤ overlap (fun x => ∑ ξ, κ ξ*p ξ x) r := by
  unfold overlap
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => le_min ?_ ?_
  · exact sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hκ ξ)
  · calc _ ≤ ∑ ξ, κ ξ*r x := sum_le_sum fun ξ _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hκ ξ)
      _ = r x := by rw [← sum_mul,hs,one_mul]

#print axioms JointRanks.Predict.extreme_predict
#print axioms JointRanks.Predict.overlap_mix
end JointRanks.Predict
