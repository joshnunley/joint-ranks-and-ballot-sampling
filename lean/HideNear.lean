import HideExact

/-! Elections that agree on every d positions up to small errors. The bound holds for a
number of draws that is limited by the size of the errors. -/
noncomputable section
namespace JointRanks.Hide
open Finset Filter Real JointRanks.Rare JointRanks.Node JointRanks.Reading
open JointRanks.Rankings (later gain later_nonneg)
variable {r : ℕ} {x : Fin r → ℝ} {y : ℝ}

/-- Size of the errors for nodes of order s = v+2g+2. -/
def leak (d s v g : ℕ) : ℝ :=
  ((d:ℝ)+1)*((g:ℝ)^2+2*d)/(s*(g:ℝ)^3)*exp (-Degree.cost ((d-1:ℕ):ℝ) v)

theorem leak_nonneg (d s v g : ℕ) : 0 ≤ leak d s v g := by unfold leak; positivity

/-- The repaired pair with all that is needed from it. -/
theorem repaired_pair {m b d s v g : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hl : 1 ≤ log (m:ℝ)) (hg : 0 < g) (hs : s = v+(2*g+2)) (hv : v+1 < d)
    (hd : d ≤ v*s) (hsl : (s:ℝ) ≤ log m) (hdl : (d:ℝ) ≤ log m) (hb0 : 0 < b)
    (hbu : (b:ℝ)*log m^2 ≤ √m) (hbl : (1-δ/4)*(log m/2) ≤ log b-r) (hb : 16/δ*log m^4+1 ≤ b)
    (herr : 1152*leak d s v g/ε ≤ δ/8) : ∃ z a w : Index s ⊕ Fin (d-1+1) → ℝ,
      Fine m b d s r δ z a w ∧ (∀ j k, j+k+1 = d → Close ε z a w j k) ∧
      ((d:ℝ)+1)*(mom a z 1 0-mom w z 0 0) ≤ 72*leak d s v g := by
  have hs0 : 0 < s := by omega
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs0
  have hl0 : 0 < log (m:ℝ) := by linarith
  have hpair : Pair (at' s) (oddLaw s g) (evenLaw s g) := node_pair hs0 hg
  have hnear := node_near (n:=d-1) hg hs (by omega) (by omega)
  obtain ⟨a',w',M,hM0,hM,hP,hC,hinl,hinr,hgap⟩ := repair hpair (d-1) hε hε1 hnear
  have hMδ : M ≤ δ/8 := by
    refine hM.trans (le_trans ?_ herr)
    refine div_le_div_of_nonneg_right ?_ hε.le
    have e1 : ((d-1:ℕ):ℝ) ≤ d := Nat.cast_le.mpr (Nat.sub_le _ _)
    have e2 : ((d-1:ℕ):ℝ)+2 = (d:ℝ)+1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [e2]; unfold leak
    calc _ ≤ 144*((d:ℝ)+1)*(8*((g:ℝ)^2+2*d)/(s*(g:ℝ)^3)*exp (-Degree.cost ((d-1:ℕ):ℝ) v)) := by
          gcongr
      _ = _ := by ring
  have hZ : 0 < 1+M := by linarith
  have hw0 : w' (.inl (some ⟨0,by omega⟩)) = 1/(s:ℝ)^2/(1+M) := by
    rw [hinl]
    change (if Even 0 then taper s g 0/(s:ℝ)^2 else 0)/(1+M) = _
    rw [if_pos Even.zero,taper_zero hg]
  obtain ⟨f1,f2,f3⟩ := fine_atom hP (.inl (some ⟨0,by omega⟩)) (by
      change place s 0 = 0
      unfold place; simp) hδ hδ1 hl hs0 hsl (fun i hi => by
      rcases i with (_ | t) | j
      · left; rw [hinl]; exact zero_div _
      · refine .inr (le_trans ?_ (place_far hs0 (t:=t.val) ?_ t.isLt))
        · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
        · refine Nat.pos_of_ne_zero fun h => hi ?_
          congr 2; exact Fin.ext h
      · right
        change _ ≤ ((j.val:ℝ)+1)/(((d-1:ℕ):ℝ)+2)
        have e2 : ((d-1:ℕ):ℝ)+2 = (d:ℝ)+1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [e2,div_le_div_iff₀ (by positivity) (by positivity)]
        have h1 : (0:ℝ) ≤ j.val := Nat.cast_nonneg _
        have h2 : (d:ℝ)+1 ≤ 4*log m^2 := by nlinarith
        nlinarith [sq_nonneg (log (m:ℝ))]) hb
    (by
      rw [hw0,div_div]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (1-δ/4)*(1+M) ≤ 1 := by nlinarith
      nlinarith [sq_pos_of_pos hs'])
    (by rw [hw0]; exact div_le_self (by positivity) (by linarith))
  exact ⟨_,a',w',{
    pair := hP
    order := hs0
    block := hb0
    upper := hbu
    lower := hbl
    reads := hdl
    alone := f1
    only := f2
    mass := f3 },fun j k hj => hC j k (by omega),by
      refine (mul_le_mul_of_nonneg_left hgap (by positivity)).trans ?_
      have e1 : ((d-1:ℕ):ℝ) ≤ d := Nat.cast_le.mpr (Nat.sub_le _ _)
      unfold leak
      calc _ ≤ ((d:ℝ)+1)*(9*(8*((g:ℝ)^2+2*d)/(s*(g:ℝ)^3)*exp (-Degree.cost ((d-1:ℕ):ℝ) v))) := by
            gcongr
        _ = _ := by ring⟩

/-- Cost of T repeated comparisons. -/
theorem repeat_cost {δ q : ℝ} {T : ℕ} (hδ : 0 < δ) (hδ1 : δ < 1) (hT : 0 < T) (hq : q ≤ 1/2)
    (hTq : T*q ≤ δ) : 0 < (1+δ/T)*(1-q)⁻¹ ∧ ((1+δ/T)*(1-q)⁻¹)^T ≤ ((1-δ)^2)⁻¹ := by
  have hT' : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have h1 : (1+δ/T)^T ≤ (1-δ)⁻¹ := by
    calc _ ≤ exp (δ/T)^T := by
          refine pow_le_pow_left₀ (by positivity) ?_ T
          linarith [add_one_le_exp (δ/T)]
      _ = exp δ := by rw [← exp_nat_mul]; congr 1; field_simp
      _ ≤ _ := by
          rw [← inv_inv (exp δ),← exp_neg]
          exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp (-δ)])
  have h2 : 1-δ ≤ (1-q)^T := by
    have := one_add_mul_le_pow (show (-2:ℝ) ≤ -q by linarith) T
    rw [← sub_eq_add_neg] at this
    linarith
  have h3 : 0 < 1-q := by linarith
  refine ⟨by positivity,?_⟩
  rw [mul_pow,inv_pow,sq,mul_inv]
  have : ((1-q)^T)⁻¹ ≤ (1-δ)⁻¹ := inv_anti₀ (by linarith) h2
  have h4 : 0 ≤ (1-δ)⁻¹ := inv_nonneg.mpr (by linarith)
  exact mul_le_mul h1 this (by positivity) h4

/-- The length of the block and its bounds. -/
theorem block_facts (r : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) : ∀ᶠ m : ℕ in atTop, ∀ T : ℕ, √(m:ℝ) ≤ T →
    log T ≤ (1/2+δ/16)*log m → ∃ b : ℕ, 0 < b ∧ (b:ℝ)*log m^2 ≤ √m ∧
      (1-δ/4)*(log m/2) ≤ log b-r ∧ 16/δ*log m^4+1 ≤ b ∧ (b:ℝ)*(T*log m^4) ≤ m := by
  filter_upwards [master_pow 1 2,exp_big (2*exp r) 4 (show 0 < δ/16 by positivity),
    exp_big (16/δ+1) 4 (show (0:ℝ) < 1/4 by norm_num),eventually_gt_atTop 0]
    with m ⟨a1,b1⟩ e1 e2 hm T hT hT2
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  set l := log (m:ℝ) with hl
  have hl0 : 0 < l := by linarith
  have hR : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hT0 : (0:ℝ) < T := hR.trans_le hT
  have hTe : (T:ℝ) ≤ exp ((1/2+δ/16)*l) := (log_le_iff_le_exp hT0).mp hT2
  have hme : (m:ℝ) = exp l := (exp_log hm').symm
  set q := (m:ℝ)/(T*l^4) with hq
  have hq1 : exp ((1-δ/4)*(l/2)+r)*2 ≤ q := by
    rw [hq,le_div_iff₀ (by positivity)]
    calc _ ≤ exp ((1-δ/4)*(l/2)+r)*2*(exp ((1/2+δ/16)*l)*l^4) := by gcongr
      _ = exp ((1-δ/4)*(l/2))*exp ((1/2+δ/16)*l)*(2*exp r*l^4) := by rw [exp_add]; ring
      _ ≤ exp ((1-δ/4)*(l/2))*exp ((1/2+δ/16)*l)*exp (δ/16*l) := by gcongr
      _ = m := by rw [hme,← exp_add,← exp_add]; congr 1; ring
  have he : (1:ℝ) ≤ exp ((1-δ/4)*(l/2)+r) := by
    refine one_le_exp ?_
    have h1 : 0 ≤ 1-δ/4 := by linarith
    positivity
  have hq2 : 1 ≤ q := by linarith
  have hb1 : ((⌊q⌋₊:ℕ):ℝ) ≤ q := Nat.floor_le (by linarith)
  have hb2 : exp ((1-δ/4)*(l/2)+r) ≤ (⌊q⌋₊:ℕ) := by
    have := Nat.lt_floor_add_one q
    linarith
  have hb0 : 0 < ⌊q⌋₊ := Nat.floor_pos.mpr hq2
  have hb3 : ((⌊q⌋₊:ℕ):ℝ)*(T*l^4) ≤ m := (le_div_iff₀ (by positivity)).mp hb1
  refine ⟨⌊q⌋₊,hb0,?_,?_,?_,hb3⟩
  · have hb0' : (0:ℝ) ≤ (⌊q⌋₊:ℕ) := Nat.cast_nonneg _
    have h1 : ((⌊q⌋₊:ℕ):ℝ)*l^2*√m ≤ √m*√m := by
      rw [mul_self_sqrt hm'.le]
      refine le_trans ?_ hb3
      have h2 : l^2 ≤ l^4 := pow_le_pow_right₀ a1 (by norm_num)
      calc _ = ((⌊q⌋₊:ℕ):ℝ)*(√m*l^2) := by ring
        _ ≤ _ := by gcongr
    exact le_of_mul_le_mul_right h1 hR
  · rw [le_sub_iff_add_le,le_log_iff_exp_le (Nat.cast_pos.mpr hb0)]; exact hb2
  · refine le_trans ?_ hb2
    have h1 : 1 ≤ l^4 := one_le_pow₀ a1
    calc _ ≤ (16/δ+1)*l^4 := by linarith
      _ ≤ exp (1/4*l) := e2
      _ ≤ _ := by
        refine exp_le_exp.mpr ?_
        have h2 : 1/4*l ≤ (1-δ/4)*(l/2) := by nlinarith
        have : (0:ℝ) ≤ r := Nat.cast_nonneg _
        linarith

theorem group_large (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) (hs : ∑ i, x i+y ≤ 1) {h₀ : ℝ} (h0 : 0 < h₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop, ∀ s d : ℕ, 0 < s → h₀ ≤ log m/(2*(s:ℝ)^2) →
      (d:ℝ) ≤ log m → c*(√(m*log m)/s) ≤ groupSize m s x y ∧ d < groupSize m s x y := by
  obtain ⟨c,hc,hC⟩ := sizes_large hx hy hs h0 (δ:=1) one_pos
  refine ⟨c/√2,by positivity,?_⟩
  filter_upwards [hC,master_pow 1 1,eventually_gt_atTop 0] with m hC ⟨a1,_⟩ hm s d hs0 hh hd
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs0
  have hs0' : (0:ℝ) < s := by linarith
  have hl0 : 0 < log (m:ℝ) := by linarith
  obtain ⟨h1,_,_,h2⟩ := hC _ 0 d hh (div_le_self hl0.le (by nlinarith))
    (by simp) hd
  refine ⟨le_trans (le_of_eq ?_) h2,h1.reads⟩
  have e1 : √((m:ℝ)*(log m/(2*(s:ℝ)^2))) = √(m*log m)/(√2*s) := by
    have e2 : √(2*(s:ℝ)^2) = √2*s := by rw [sqrt_mul (by norm_num),sqrt_sq hs0'.le]
    rw [← mul_div_assoc,sqrt_div (by positivity),e2]
  rw [e1]; field_simp

/-- The error that the hidden group can absorb. -/
theorem allowed_error {δ c K d T M s l : ℝ} {e : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hT0 : 0 < T)
    (hM0 : 0 < M) (hs' : 0 < s) (hsl : s ≤ l) (hdl : d ≤ l) (hK : c*(M/s) ≤ K) (hKd : d < K)
    (hlM : 2/c*l*l ≤ M) (he : 0 ≤ e) (herr : e*(1+T*s/M) ≤ δ/(8*(1152*(1+2/(δ*c))))) :
    ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ δ/T*(K-d) ∧ 1152*e/ε ≤ δ/8 := by
  have hKd' : 0 < K-d := sub_pos.mpr hKd
  have hl0 : 0 < l := by linarith
  have hKh : c*(M/s)/2 ≤ K-d := by
    have h1 : 2*l ≤ c*(M/s) := by
      rw [← mul_div_assoc,le_div_iff₀ hs']
      calc 2*l*s ≤ 2*l*l := by gcongr
        _ = c*(2/c*l*l) := by field_simp
        _ ≤ _ := by gcongr
    linarith
  refine ⟨min 1 (δ/T*(K-d)),lt_min one_pos (by positivity),min_le_left _ _,min_le_right _ _,?_⟩
  have hεi : 1/(min 1 (δ/T*(K-d))) ≤ (1+2/(δ*c))*(1+T*s/M) := by
    have h1 : 1/(δ/T*(K-d)) ≤ 2/(δ*c)*(T*s/M) := by
      calc _ ≤ 1/(δ/T*(c*(M/s)/2)) := by gcongr
        _ = _ := by field_simp
    have h2 : 0 ≤ T*s/M := by positivity
    have h3 : 0 ≤ 2/(δ*c) := by positivity
    have h4 : 0 ≤ 2/(δ*c)*(T*s/M) := by positivity
    have h5 : (1+2/(δ*c))*(1+T*s/M) = 1+2/(δ*c)+T*s/M+2/(δ*c)*(T*s/M) := by ring
    rw [h5]
    rcases min_choice 1 (δ/T*(K-d)) with h | h <;> rw [h]
    · rw [div_one]; linarith
    · linarith
  have hB0 : 0 < 1+2/(δ*c) := by positivity
  calc _ = 1152*e*(1/(min 1 (δ/T*(K-d)))) := by ring
    _ ≤ 1152*e*((1+2/(δ*c))*(1+T*s/M)) := by gcongr
    _ = 1152*(1+2/(δ*c))*(e*(1+T*s/M)) := by ring
    _ ≤ 1152*(1+2/(δ*c))*(δ/(8*(1152*(1+2/(δ*c))))) := by gcongr
    _ = _ := by field_simp

/-- Fillers rarely meet. -/
theorem fillers_rare {δ l : ℝ} {m b d L T : ℕ} (hδ : 0 < δ) (hl : 8 ≤ l) (hm : 0 < m)
    (h8 : 8*l^2 ≤ √(m:ℝ)) (hδl : 4/δ ≤ l) (hL : L = ⌊(m:ℝ)/l⌋₊) (hbL : 2*b ≤ L) (hdb : d ≤ b)
    (hd : (d:ℝ) ≤ l) (hb : (b:ℝ)*(T*l^4) ≤ m) (hT : 0 < T) :
    0 < (L:ℝ)-d ∧ (T:ℝ)*(d*(b/((L:ℝ)-d))) ≤ δ/2 := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hT0 : (0:ℝ) < T := Nat.cast_pos.mpr hT
  have hl0 : 0 < l := by linarith
  have hLlow : (m:ℝ)/(2*l) ≤ L := by
    have h1 := Nat.lt_floor_add_one ((m:ℝ)/l)
    rw [← hL] at h1
    have h2 : 1 ≤ (m:ℝ)/(2*l) := by
      rw [le_div_iff₀ (by positivity)]
      have h3 : √(m:ℝ)*√m = m := mul_self_sqrt hm'.le
      have h4 : 2*l ≤ 8*l^2 := by nlinarith
      have h5 : 1 ≤ √(m:ℝ) := by nlinarith
      nlinarith
    have h3 : (m:ℝ)/l = 2*(m/(2*l)) := by field_simp
    linarith
  have hLd : (m:ℝ)/(4*l) ≤ (L:ℝ)-d := by
    have h1 : (2*b:ℝ) ≤ L := by exact_mod_cast hbL
    have h2 : (d:ℝ) ≤ b := Nat.cast_le.mpr hdb
    have h3 : (m:ℝ)/(2*l) = 2*(m/(4*l)) := by field_simp; ring
    linarith
  have h0 : 0 < (m:ℝ)/(4*l) := by positivity
  have hLd0 := lt_of_lt_of_le h0 hLd
  refine ⟨hLd0,?_⟩
  calc _ ≤ (T:ℝ)*(l*(b/(m/(4*l)))) := by gcongr
    _ = (b:ℝ)*(T*l^4)*(4/(m*l^2)) := by field_simp
    _ ≤ m*(4/(m*l^2)) := by gcongr
    _ = 4/l^2 := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hδ] at hδl
      nlinarith

theorem lift_cost {t E lam N W : ℝ} (ht : 0 < t) (hlam : 0 < lam) (h : lam ≤ (t^2)⁻¹) (hW : 0 < W)
    (hN : 0 ≤ N/W) {D : ℝ} (hE : t/D*E ≤ N/W) : t^3/D*E ≤ N/(lam*W) := by
  calc _ = t^2*(t/D*E) := by ring
    _ ≤ t^2*(N/W) := by gcongr
    _ ≤ lam⁻¹*(N/W) := by
      refine mul_le_mul_of_nonneg_right ?_ hN
      rw [le_inv_comm₀ (by positivity) hlam]
      exact h
    _ = _ := by field_simp

theorem list_near (hx : ∀ i, 0 ≤ x i) (hy : 0 < y) (hs : ∑ i, x i+y ≤ 1) {h₀ δ : ℝ} (h0 : 0 < h₀)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/10) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m : ℕ in atTop, ∀ T d s v g : ℕ,
      √(m:ℝ) ≤ T → log T ≤ (1/2+δ/16)*log m → h₀ ≤ log m/(2*(s:ℝ)^2) → (d:ℝ) ≤ log m → 0 < g →
      s = v+(2*g+2) → v+1 < d → d ≤ v*s → leak d s v g*(1+T*s/√(m*log m)) ≤ κ →
      (1-δ)^3/(1+5*δ)*(2*√(m*max 0 (worthOf x y (log m/(2*(s:ℝ)^2))))) ≤ drawCost m T d := by
  obtain ⟨_,_,hC⟩ := pair_step hx hy hs h0 hδ hδ1
  obtain ⟨c,hc,hG⟩ := group_large hx hy hs h0
  refine ⟨δ/(8*(1152*(1+2/(δ*c)))),by positivity,?_⟩
  filter_upwards [hC,hG,block_facts r hδ hδ1,master_pow (max (4/δ) 8) 2,master_pow (1/(2*h₀)) 1,
    master_pow (2/c) 2,eventually_gt_atTop 0]
    with m hC hG hB ⟨a1,b1⟩ ⟨a2,_⟩ ⟨a3,b3⟩ hm T d s v g hT hT2 hh hd hg hsv hv hdv herr
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have ha8 : 8 ≤ log (m:ℝ) := (le_max_right _ _).trans a1
  have haδ : 4/δ ≤ log (m:ℝ) := (le_max_left _ _).trans a1
  have hb8 : 8*log (m:ℝ)^2 ≤ √m := le_trans (by gcongr; exact le_max_right _ _) b1
  obtain ⟨b,hb0,hb1,hb2,hb3,hb4⟩ := hB T hT hT2
  set l := log (m:ℝ) with hl
  have hl0 : 0 < l := by linarith
  have hR : 0 < √(m:ℝ) := sqrt_pos.mpr hm'
  have hT0 : (0:ℝ) < T := hR.trans_le hT
  have hTn : 0 < T := Nat.cast_pos.mp hT0
  have hs0 : 0 < s := by omega
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs0
  have hsl : (s:ℝ) ≤ l := order_small h0 hs0 a2 hl0 hh
  have hd0 : 0 < d := by omega
  obtain ⟨hK1,hK2⟩ := hG s d hs0 hh hd
  have hM0 : 0 < √((m:ℝ)*l) := sqrt_pos.mpr (by positivity)
  have hlM : 2/c*l*l ≤ √((m:ℝ)*l) := by
    have h3 : √(m:ℝ) ≤ √((m:ℝ)*l) := sqrt_le_sqrt (le_mul_of_one_le_right hm'.le (by linarith))
    exact le_trans (le_of_eq (by ring)) (b3.trans h3)
  obtain ⟨ε,hε0,hε1,hε2,herr'⟩ := allowed_error hδ hc hT0 hM0 hs' hsl hd hK1 (Nat.cast_lt.mpr hK2)
    hlM (leak_nonneg d s v g) herr
  obtain ⟨z,a,w,hF,hclose,_⟩ := repaired_pair (r:=r) hδ hδ1 hε0 hε1 (by linarith) hg hsv hv
    hdv hsl hd hb0 hb1 hb2 hb3 herr'
  obtain ⟨_,_,_,hK0,k,L,o,A,W,hL,hbL,hA,⟨e⟩,hR',hW,hcap,hfin⟩ := hC b d s _ z a w hh hF
  have hbd : d ≤ b := by
    have h1 : (d:ℝ) ≤ b := by
      refine hd.trans (le_trans ?_ hb3)
      have h2 : l ≤ l^4 := le_self_pow₀ (by linarith) (by norm_num)
      have h3 : 1*l^4 ≤ 16/δ*l^4 := by
        gcongr; rw [le_div_iff₀ hδ]; linarith
      linarith
    exact_mod_cast h1
  have hdb : d ≠ b := by
    intro h
    have h2 : l ≤ l^4 := le_self_pow₀ (by linarith) (by norm_num)
    have h3 : 1*l^4 ≤ 16/δ*l^4 := by
      gcongr; rw [le_div_iff₀ hδ]; linarith
    have h4 : (b:ℝ) ≤ l := by rw [← h]; exact hd
    linarith
  obtain ⟨hLd,hTq⟩ := fillers_rare hδ ha8 hm hb8 haδ hL hbL hbd hd hb4 hTn
  have hT1 : (1:ℝ) ≤ T := by exact_mod_cast hTn
  have hq0 : 0 ≤ (d:ℝ)*(b/((L:ℝ)-d)) := by positivity
  have hq2 : (d:ℝ)*(b/((L:ℝ)-d)) ≤ 1/2 := by
    have := mul_le_mul_of_nonneg_right hT1 hq0
    linarith
  obtain ⟨r1,r2⟩ := repeat_cost hδ (by linarith) hTn hq2 (hTq.trans (by linarith))
  have hη1 : δ/T ≤ 1 := by rw [div_le_one hT0]; linarith
  have hnear := hide_near (T:=T) (η:=δ/T) hR' e (by rw [hA]; exact hK2) hd0 hbd (by positivity)
    (fun j k hj => by
      rw [hA]; exact (favored_near hF.pair hb0 hK0 hε0.le hclose hj hbd).1)
    (fun j k hj => by
      rw [hA]
      refine (favored_near hF.pair hb0 hK0 hε0.le hclose hj hbd).2.trans ?_
      exact mul_le_mul_of_nonneg_right hε2 (hR'.flags.pos (by omega)))
    (by omega) (lt_of_le_of_lt hq2 (by norm_num)) hx hy.le hW (hcap (δ/T) (by positivity) hη1)
  refine le_trans ?_ hnear
  have hδ0 : 0 < 1-δ := by linarith
  have hlam : 0 < ((1+δ/T)*(1-(d:ℝ)*(b/((L:ℝ)-d)))⁻¹)^T := pow_pos r1 T
  refine lift_cost hδ0 hlam r2 hW (le_trans (by positivity) hfin) hfin

#print axioms JointRanks.Hide.list_near
end JointRanks.Hide
