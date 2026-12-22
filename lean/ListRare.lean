import HideNear
import HideRare

/-! Elections that agree on every d positions up to errors with a small second moment.
The number of draws may be larger than in the direct comparison. -/
noncomputable section
namespace JointRanks.Hide
open Finset Filter Real JointRanks.Rare JointRanks.Node JointRanks.Reading
open JointRanks.Rankings (later gain later_nonneg)
variable {r : ℕ} {x : Fin r → ℝ} {y : ℝ}

theorem modest_pair {ι : Type} [Fintype ι] {z a w : ι → ℝ} {b d : ℕ} {K p D E : ℝ}
    (h : Pair z a w) (hb : 0 < b) (hK : (b:ℝ) < K) (hd0 : 0 < d) (hdb : d ≤ b) (hp : 1 ≤ p)
    (hD : 0 ≤ D) (hpD : p*D ≤ 1) (hr : 2*(d:ℝ) < K) (hc : ∀ j k, j+k+1 = d → Close D z a w j k)
    (hE : ((d:ℝ)+1)*(mom a z 1 0-mom w z 0 0) ≤ E) :
    Modest d K p D (flagged b K z a w) (favored b K z w) ∧
      d*gapOf K (flagged b K z a w) (favored b K z w) 0 0 ≤ E := by
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hK0 : 0 < K := hb'.trans hK
  have hn := fun j k (hj : j+k+1 ≤ d) => favored_near h hb hK hD hc hj hdb
  have hM : Modest d K p D (flagged b K z a w) (favored b K z w) := {
    order := hp
    error := hD
    small := hpD
    room := hr
    sign := fun j k hj => (hn j k hj).1
    close := fun j k hj => by
      obtain ⟨h1,h2⟩ := hn j k hj
      refine le_trans ?_ h2
      unfold gapOf
      exact le_mul_of_one_le_left (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) j]) }
  refine ⟨hM,le_trans ?_ hE⟩
  have h1 : gapOf K (flagged b K z a w) (favored b K z w) 0 0 =
      (1-b/K)*(mom a z 1 0-mom w z 0 0) := by
    unfold gapOf flagged favored
    simp only [Nat.zero_add]
    field_simp
    ring
  have h2 := (close_all hc (d-1) 0 0 (by omega)).1
  simp only [Nat.zero_add] at h2
  have h3 : 0 ≤ (b:ℝ)/K := by positivity
  rw [h1]
  have h4 : 0 ≤ mom a z 1 0-mom w z 0 0 := by linarith
  have h5 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  calc _ ≤ (d:ℝ)*(1*(mom a z 1 0-mom w z 0 0)) := by gcongr; linarith
    _ ≤ _ := by linarith

/-- The remainder is small when the growth of the moment is. -/
theorem remainder_small {δ G l : ℝ} {m n T : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) (hm : 0 < m)
    (hl : l = log m) (hδl : 4/δ ≤ l) (hG : 0 ≤ G) (hTG : T*G ≤ l) (hn : 16*l/δ ≤ n) :
    (m:ℝ)*(((1+δ/2)^n)⁻¹*(1+G)^T) ≤ δ/2 := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hme : (m:ℝ) = exp l := by rw [hl,exp_log hm']
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hδl
  have h1 : (1+G)^T ≤ exp l := by
    calc _ ≤ exp G^T := pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp G]) T
      _ = exp (T*G) := by rw [← exp_nat_mul]
      _ ≤ _ := exp_le_exp.mpr hTG
  have h2 : exp (4*l) ≤ (1+δ/2)^n := by
    have h3 : exp (δ/4) ≤ 1+δ/2 := by
      have := (abs_le.mp (abs_exp_sub_one_sub_id_le (show |δ/4| ≤ 1 by
        rw [abs_of_pos (by positivity)]; linarith))).2
      nlinarith
    calc _ ≤ exp (n*(δ/4)) := by
          refine exp_le_exp.mpr ?_
          rw [div_le_iff₀ hδ] at hn; linarith
      _ = exp (δ/4)^n := by rw [← exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h3 n
  have h3 : ((1+δ/2)^n)⁻¹ ≤ exp (-(4*l)) := by
    rw [exp_neg]; exact inv_anti₀ (exp_pos _) h2
  calc _ ≤ exp l*(exp (-(4*l))*exp l) := by rw [hme]; gcongr
    _ = (exp (2*l))⁻¹ := by rw [← exp_neg,← exp_add,← exp_add]; congr 1; ring
    _ ≤ (l)⁻¹ := inv_anti₀ hl0 (by linarith [add_one_le_exp (2*l)])
    _ ≤ (4/δ)⁻¹ := inv_anti₀ (by positivity) hδl
    _ ≤ _ := by rw [inv_div]; linarith

/-- The growth of the moment over all draws. -/
theorem growth_small {δ c K d T M s l lk p gap : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hK0 : 0 < K)
    (hd : 0 ≤ d) (hT : 0 ≤ T) (hM : 0 < M) (hs : 0 < s) (hl : 0 < l) (hlk : 0 ≤ lk) (hp : 0 ≤ p)
    (hpl : p ≤ 18*l/δ) (hK : c*(M/s) ≤ K) (hdK : 2*d < K) (hg0 : 0 ≤ gap) (hg : d*gap ≤ 72*lk)
    (herr : l*lk^2*(T*s/M) ≤ c*δ^3/(18^2*9216*144)) :
    T*(p^2*(9216*lk/δ)*(1+d/(K-d))*(d*gap)/K) ≤ l := by
  have hKd : 0 < K-d := by linarith
  have h1 : 1+d/(K-d) ≤ 2 := by
    have : d/(K-d) ≤ 1 := (div_le_one hKd).mpr (by linarith)
    linarith
  have h2 : 1/K ≤ s/(c*M) := by
    rw [div_le_div_iff₀ hK0 (by positivity)]
    rw [← mul_div_assoc,div_le_iff₀ hs] at hK
    linarith
  have h3 : 0 ≤ d/(K-d) := by positivity
  calc _ = T*(p^2*(9216*lk/δ)*(1+d/(K-d))*(d*gap))*(1/K) := by ring
    _ ≤ T*((18*l/δ)^2*(9216*lk/δ)*2*(72*lk))*(s/(c*M)) := by gcongr
    _ = l*(18^2*9216*144/(c*δ^3))*(l*lk^2*(T*s/M)) := by field_simp; ring
    _ ≤ l*(18^2*9216*144/(c*δ^3))*(c*δ^3/(18^2*9216*144)) := by gcongr
    _ = _ := by field_simp

theorem repeat_rare {δ q : ℝ} {T : ℕ} (hδ : 0 < δ) (hδ1 : δ < 1) (hq0 : 0 ≤ q) (hq : q ≤ 1/2)
    (hTq : T*q ≤ δ) : 0 < (1-q)⁻¹^T*(1+δ) ∧ (1-q)⁻¹^T*(1+δ) ≤ ((1-δ)^2)⁻¹ := by
  have h2 : 1-δ ≤ (1-q)^T := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ -q by linarith) T
    rw [← sub_eq_add_neg] at this
    linarith
  have h3 : 0 < 1-q := by linarith
  have h0 : 0 < 1-δ := by linarith
  refine ⟨by positivity,?_⟩
  rw [inv_pow,sq,mul_inv]
  have h4 : ((1-q)^T)⁻¹ ≤ (1-δ)⁻¹ := inv_anti₀ h0 h2
  have h5 : 1+δ ≤ (1-δ)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) h0,inv_eq_one_div,le_div_iff₀ (by linarith)]
    nlinarith
  have h6 : 0 ≤ (1-δ)⁻¹ := inv_nonneg.mpr h0.le
  exact mul_le_mul h4 h5 (by linarith) h6

/-- The relative error and the order of the moment. -/
theorem rare_choice {δ l lk : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) (hl : 8 ≤ l) (hlk : 0 < lk)
    (h : l*lk ≤ δ^2/(18*9216)) : 0 < 9216*lk/δ ∧ 9216*lk/δ ≤ 1 ∧ 1152*lk/(9216*lk/δ) ≤ δ/8 ∧
      ∃ n : ℕ, 16*l/δ ≤ n ∧ (n:ℝ)+1 ≤ 18*l/δ ∧ ((n:ℝ)+1)*(9216*lk/δ) ≤ 1 := by
  have hl0 : 0 < l := by linarith
  have hD0 : 0 < 9216*lk/δ := by positivity
  have hDl : 18*l/δ*(9216*lk/δ) ≤ 1 := by
    calc _ = 18*9216/δ^2*(l*lk) := by field_simp
      _ ≤ 18*9216/δ^2*(δ^2/(18*9216)) := by gcongr
      _ = 1 := by field_simp
  have hlδ : 1 ≤ l/δ := by rw [le_div_iff₀ hδ]; linarith
  refine ⟨hD0,?_,?_,⌈16*l/δ⌉₊,Nat.le_ceil _,?_⟩
  · refine le_trans ?_ hDl
    refine le_mul_of_one_le_left hD0.le ?_
    rw [mul_div_assoc]; linarith
  · refine le_of_eq ?_; field_simp; norm_num
  · have hn2 : ((⌈16*l/δ⌉₊:ℕ):ℝ)+1 ≤ 18*l/δ := by
      have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 16*l/δ by positivity)).le
      have h2 : 18*l/δ = 16*l/δ+2*(l/δ) := by ring
      linarith
    exact ⟨hn2,(mul_le_mul_of_nonneg_right hn2 hD0.le).trans hDl⟩

/-- The hidden group is much larger than the number of reads. -/
theorem group_room {c d s l M K : ℝ} (hc : 0 < c) (hs : 0 < s) (hl : 0 < l) (hd0 : 0 ≤ d)
    (hd : d ≤ l) (hsl : s ≤ l) (hM : 3/c*l*l ≤ M) (hK : c*(M/s) ≤ K) : 2*d < K := by
  refine lt_of_lt_of_le ?_ hK
  rw [← mul_div_assoc,lt_div_iff₀ hs]
  have h1 : 3*l*l ≤ c*M := by
    calc _ = c*(3/c*l*l) := by field_simp
      _ ≤ _ := by gcongr
  have h2 : d*s ≤ l*l := mul_le_mul hd hsl hs.le hl.le
  nlinarith [mul_pos hl hl]

/-- The draws repeat no filler, and the block is longer than the reads. -/
theorem block_room {δ l : ℝ} {b d : ℕ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) (hl : 8 ≤ l) (hd : (d:ℝ) ≤ l)
    (hb : 16/δ*l^4+1 ≤ b) : (l+1 ≤ (b:ℝ)) ∧ d < b := by
  have hll : l+1 ≤ (b:ℝ) := by
    refine le_trans ?_ hb
    refine add_le_add_left ?_ 1
    have h2 : l ≤ l^4 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : 2*l^4 ≤ 16/δ*l^4 := by
      gcongr; rw [le_div_iff₀ hδ]; linarith
    linarith
  exact ⟨hll,by exact_mod_cast (show (d:ℝ) < b by linarith)⟩

theorem list_rare (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) (hs : ∑ i, x i+y ≤ 1) {h₀ δ : ℝ} (h0 : 0 < h₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m : ℕ in atTop, ∀ T d s v g : ℕ,
      √(m:ℝ) ≤ T → log T ≤ (1/2+δ/16)*log m → h₀ ≤ log m/(2*(s:ℝ)^2) → (d:ℝ) ≤ log m → 0 < g →
      s = v+(2*g+2) → v+1 < d → d ≤ v*s → log m*leak d s v g ≤ κ →
      log m*leak d s v g^2*(T*s/√(m*log m)) ≤ κ →
      (1-δ)^3/(1+5*δ)*(2*√(m*max 0 (worthOf x y (log m/(2*(s:ℝ)^2))))) ≤ drawCost m T d := by
  obtain ⟨_,_,hC⟩ := pair_step hx hy hs h0 hδ hδ1
  obtain ⟨c,hc,hG⟩ := group_large hx hy hs h0
  refine ⟨min (δ^2/(18*9216)) (c*δ^3/(18^2*9216*144)),by positivity,?_⟩
  filter_upwards [hC,hG,block_facts r hδ hδ1,master_pow (max (4/δ) 8) 2,master_pow (1/(2*h₀)) 1,
    master_pow (3/c) 2,eventually_gt_atTop 0]
    with m hC hG hB ⟨a1,b1⟩ ⟨a2,_⟩ ⟨a3,b3⟩ hm T d s v g hT hT2 hh hd hg hsv hv hdv herr herr2
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have ha8 : 8 ≤ log (m:ℝ) := (le_max_right _ _).trans a1
  have haδ : 4/δ ≤ log (m:ℝ) := (le_max_left _ _).trans a1
  have hb8 : 8*log (m:ℝ)^2 ≤ √m := le_trans (by gcongr; exact le_max_right _ _) b1
  obtain ⟨b,hb0,hb1,hb2,hb3,hb4⟩ := hB T hT hT2
  have hk1 := herr.trans (min_le_left _ _)
  have hk2 := herr2.trans (min_le_right _ _)
  set l := log (m:ℝ) with hl
  have hl0 : 0 < l := by linarith
  have hR : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hT0 : (0:ℝ) < T := hR.trans_le hT
  have hTn : 0 < T := Nat.cast_pos.mp hT0
  have hs0 : 0 < s := by omega
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs0
  have hsl : (s:ℝ) ≤ l := order_small h0 hs0 a2 hl0 hh
  have hd0 : 0 < d := by omega
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd0
  obtain ⟨hK1,hK2⟩ := hG s d hs0 hh hd
  have hM0 : 0 < √((m:ℝ)*l) := sqrt_pos.mpr (by positivity)
  have hlM : 3/c*l*l ≤ √((m:ℝ)*l) := by
    have h3 : √(m:ℝ) ≤ √((m:ℝ)*l) := sqrt_le_sqrt (le_mul_of_one_le_right hm'.le (by linarith))
    exact le_trans (le_of_eq (by ring)) (b3.trans h3)
  have hlk : 0 < leak d s v g := by
    have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
    unfold leak; positivity
  obtain ⟨hD0,hD1,herr',n,hn1,hn2,hn3⟩ := rare_choice hδ hδ1 ha8 hlk hk1
  obtain ⟨z,a,w,hF,hclose,hgap⟩ := repaired_pair (r:=r) hδ hδ1 hD0 hD1 (by linarith) hg hsv hv
    hdv hsl hd hb0 hb1 hb2 hb3 herr'
  obtain ⟨_,_,_,hK0,k,L,o,A,W,hL,hbL,hA,⟨e⟩,hR',hW,hcap,hfin⟩ := hC b d s _ z a w hh hF
  obtain ⟨hll,hbd⟩ := block_room hδ hδ1 ha8 hd hb3
  obtain ⟨hLd,hTq⟩ := fillers_rare hδ ha8 hm hb8 haδ hL hbL hbd.le hd hb4 hTn
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hTn
  have hq0 : 0 ≤ (d:ℝ)*(b/((L:ℝ)-d)) := by positivity
  have hq2 : (d:ℝ)*(b/((L:ℝ)-d)) ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_right hT1 hq0
    linarith
  obtain ⟨r1,r2⟩ := repeat_rare hδ (by linarith) hq0 hq2 (hTq.trans (by linarith))
  have h2dK : 2*(d:ℝ) < groupSize m s x y :=
    group_room hc hs' hl0 (Nat.cast_nonneg d) hd hsl hlM hK1
  obtain ⟨hM,hgE⟩ := modest_pair (K:=groupSize m s x y) (p:=(n:ℝ)+1) hF.pair hb0 hK0 hd0 hbd.le
    (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hD0.le
    hn3 h2dK hclose hgap
  have hg0 := gap_nonneg hM (j:=0) (k:=0) (by omega)
  have hgr := growth_nonneg hM hd0
  have hTG : T*growth d (groupSize m s x y) ((n:ℝ)+1) (9216*leak d s v g/δ)
      (flagged b (groupSize m s x y) z a w) (favored b (groupSize m s x y) z w) ≤ l := by
    unfold growth
    exact growth_small hδ hc (by linarith) (by linarith) hT0.le hM0 hs' hl0 hlk.le (by positivity)
      hn2 hK1 h2dK hg0 hgE hk2
  have hrem := remainder_small hδ hδ1 hm hl haδ hgr hTG hn1
  have hrare := hide_rare (ε:=δ/2) (n:=n) (D:=9216*leak d s v g/δ) hR' e hd0 hbd.le (by positivity)
    (by rw [hA]; exact hM) (by omega) (lt_of_le_of_lt hq2 (by norm_num)) hx hy.le hW
    (hcap 1 zero_le_one le_rfl) T (by rw [hA]; exact hrem)
  refine le_trans ?_ hrare
  have hδ0 : 0 < 1-δ := by linarith
  refine (lift_cost hδ0 r1 r2 hW (le_trans (by positivity) hfin) hfin).trans (le_of_eq ?_)
  congr 1
  ring

#print axioms list_rare
end JointRanks.Hide
