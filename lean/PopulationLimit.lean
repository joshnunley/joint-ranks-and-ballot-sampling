import TemplateUpper
import TemplateLower
import ListStrict
import TableLimit

/-! The cost for n voters when n/√m has a limit or diverges. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real Filter Topology JointRanks.Reading JointRanks.Rankings

section
variable {k N : ℕ} {μ : ℝ} {P : Fin N → Ballot k} {z : Fin k → ℝ} {s : Fin N → Fin k → ℝ}

/-- Every list written q times, with amounts divided by q. -/
theorem Fits.repeated (h : Fits μ P z s) {q : ℕ} (hq : 0 < q) :
    Fits (μ/(q:ℝ)^2) (fun w : Fin (N*q) => P (finProdFinEquiv.symm w).1) (fun a => 1/(q:ℝ)*z a)
      (fun w i => 1/(q:ℝ)*s (finProdFinEquiv.symm w).1 i) ∧
      ∑ w : Fin (N*q), Rankings.gain (fun i => 1/(q:ℝ)*s (finProdFinEquiv.symm w).1 i) =
        ∑ v, Rankings.gain (s v) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hsum (g : Fin N → ℝ) : ∑ w : Fin (N*q), 1/(q:ℝ)*g (finProdFinEquiv.symm w).1 = ∑ v, g v := by
    rw [Equiv.sum_comp finProdFinEquiv.symm fun e : Fin N × Fin q => 1/(q:ℝ)*g e.1,
      Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact sum_congr rfl fun v _ => by field_simp
  refine ⟨⟨fun w i => mul_nonneg (by positivity) (h.low _ _),fun w i =>
    mul_le_mul_of_nonneg_left (h.high _ _) (by positivity),fun a =>
    mul_nonneg (by positivity) (h.cost a),fun a => ?_,?_⟩,?_⟩
  · simp only [later_scale]
    rw [hsum fun v => later (s v) ((P v).symm a)]
    exact h.load a
  · rw [← mul_sum]
    have h1 := h.budget
    have h2 : μ/(q:ℝ)^2*((N*q:ℕ):ℝ) = 1/(q:ℝ)*(μ*N) := by push_cast; field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · simp only [gain_scale]
    exact hsum fun v => Rankings.gain (s v)

variable {ι : Type} {l : Filter ι} {m n q : ι → ℕ}

/-- Copies of fixed lists, each written q times, give the lower limit for all data. -/
theorem Fits.lower_limit (h : Fits μ P z s) (hμ : 0 < μ) (hN : 0 < N) (hk : 0 < k)
    (hm : Tendsto m l atTop) (hq : ∀ᶠ i in l, 0 < q i) {β : ℝ} (hβ : 0 < β) (hμβ : μ*β^2 = 1)
    (hn : Tendsto (fun i => (n i:ℝ)/(q i*√(m i:ℝ))) l (𝓝 β)) {c : ℝ}
    (hc : c < β*((∑ v, Rankings.gain (s v))/N)) :
    ∀ᶠ i in l, ∀ K : Set (Ballot (m i) → ℤ), c*√(m i:ℝ) ≤ sizedCost K (n i) := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  set S := ∑ v, Rankings.gain (s v)
  have hroot : Tendsto (fun i => √(m i:ℝ)) l atTop := tendsto_sqrt_atTop.comp (Rare.real_top hm)
  have hinv : Tendsto (fun i => 1/√(m i:ℝ)) l (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hroot
  let r (i : ι) : ℕ := n i/(N*q i)
  have hm0 := hm.eventually_gt_atTop 0
  -- the number of copies
  have hr : Tendsto (fun i => (r i:ℝ)*N/√(m i:ℝ)) l (𝓝 β) := by
    have h1 : Tendsto (fun i => (n i:ℝ)/(q i*√(m i:ℝ))-N*(1/√(m i:ℝ))) l (𝓝 (β-N*0)) :=
      hn.sub (hinv.const_mul _)
    rw [mul_zero,sub_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 hn ?_ ?_
    · filter_upwards [hq,hm0] with i a1 a2
      have b1 : (0:ℝ) < q i := Nat.cast_pos.mpr a1
      have b2 : 0 < √(m i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr a2)
      have b3 : (n i:ℝ) ≤ (r i+1)*(N*q i) := by
        have := Nat.lt_div_mul_add (a:=n i) (Nat.mul_pos hN a1)
        have b4 : n i ≤ (r i+1)*(N*q i) := by
          rw [add_mul,one_mul]; exact this.le
        exact_mod_cast b4
      have b5 : (n i:ℝ)/(q i*√(m i:ℝ))-N*(1/√(m i:ℝ)) = ((n i:ℝ)/q i-N)/√(m i:ℝ) := by field_simp
      rw [b5]
      refine div_le_div_of_nonneg_right ?_ b2.le
      rw [sub_le_iff_le_add,div_le_iff₀ b1]
      linarith
    · filter_upwards [hq,hm0] with i a1 a2
      have b1 : (0:ℝ) < q i := Nat.cast_pos.mpr a1
      have b2 : 0 < √(m i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr a2)
      have b3 : (r i:ℝ)*(N*q i) ≤ n i := by exact_mod_cast Nat.div_mul_le_self (n i) (N*q i)
      rw [← div_div]
      refine div_le_div_of_nonneg_right ?_ b2.le
      rw [le_div_iff₀ b1]
      linarith
  -- the share of fillers
  have hsmall : Tendsto (fun i => (r i:ℝ)*k/(m i:ℝ)) l (𝓝 0) := by
    have h1 := ((hr.mul hinv).mul_const ((k:ℝ)/N))
    rw [mul_zero,zero_mul] at h1
    refine h1.congr' ?_
    filter_upwards [hm0] with i a1
    have b1 : (0:ℝ) < m i := Nat.cast_pos.mpr a1
    have b2 := sqrt_pos.mpr b1
    have b3 := mul_self_sqrt b1.le
    calc _ = (r i:ℝ)*k/(√(m i:ℝ)*√(m i:ℝ)) := by field_simp
      _ = _ := by rw [b3]
  have hfill : Tendsto (fun i => 1-(r i:ℝ)*k/(m i:ℝ)) l (𝓝 1) := by
    simpa using hsmall.const_sub 1
  -- the largest column
  let W (i : ι) : ℝ := max 1 (μ*((n i:ℝ)/(q i*√(m i:ℝ)))^2/(1-(r i:ℝ)*k/(m i:ℝ)))+
    μ*N*((n i:ℝ)/(q i*√(m i:ℝ)))*(1/√(m i:ℝ))/(1-(r i:ℝ)*k/(m i:ℝ))
  have hW : Tendsto W l (𝓝 1) := by
    have h1 := ((hn.pow 2).const_mul μ).div hfill one_ne_zero
    have h2 := (((hn.const_mul (μ*N)).mul hinv).div hfill one_ne_zero)
    have h3 := ((tendsto_const_nhds (x:=(1:ℝ))).max h1).add h2
    rw [hμβ,mul_zero,zero_div,div_one,max_self,add_zero] at h3
    exact h3
  have hfinal : Tendsto (fun i => (r i:ℝ)*N/√(m i:ℝ)*(S/N)/W i) l (𝓝 (β*(S/N)/1)) :=
    (hr.mul_const _).div hW one_ne_zero
  rw [div_one] at hfinal
  filter_upwards [hq,hm0,hfinal.eventually_const_lt hc,hr.eventually_const_lt (half_lt_self hβ),
    hfill.eventually_const_lt (show (0:ℝ) < 1 from one_pos)] with i a1 a2 a3 a4 a5 K
  have b1 : (0:ℝ) < m i := Nat.cast_pos.mpr a2
  have b2 := sqrt_pos.mpr b1
  have b3 := mul_self_sqrt b1.le
  have bq : (0:ℝ) < q i := Nat.cast_pos.mpr a1
  have hr0 : 0 < r i := by
    rcases Nat.eq_zero_or_pos (r i) with h0 | h0
    · rw [h0] at a4; simp at a4; linarith
    · exact h0
  have hrk : r i*k < m i := by
    have : (r i:ℝ)*k < m i := by
      rw [sub_pos,div_lt_one b1] at a5; exact a5
    exact_mod_cast this
  obtain ⟨hf1,hf2⟩ := h.repeated a1
  have hfc : ((m i-r i*k:ℕ):ℝ) = m i*(1-(r i:ℝ)*k/m i) := by
    rw [Nat.cast_sub hrk.le]; push_cast; field_simp
  have hW0 : 0 < W i := by
    refine add_pos_of_pos_of_nonneg (lt_max_of_lt_left one_pos) ?_
    positivity
  refine le_csInf ⟨_,sized_nonempty a2 ?_ K⟩ fun F hF => ?_
  · by_contra h0
    have h0' : n i = 0 := by omega
    simp only [r,h0',Nat.zero_div] at hr0
    exact lt_irrefl _ hr0
  have hmain := hf1.replicate (K:=K) (r:=r i) (f:=m i-r i*k) (by positivity) hk hr0 (by omega)
    (by omega) (by simpa [r] using Nat.div_mul_le_self (n i) (N*q i)) hF
  rw [hf2] at hmain
  have hWe : max 1 (μ/(q i:ℝ)^2*(n i:ℝ)^2/((m i-r i*k:ℕ):ℝ))+
      μ/(q i:ℝ)^2*((N*q i:ℕ):ℝ)*n i/((m i-r i*k:ℕ):ℝ) = W i := by
    have e1 : μ/(q i:ℝ)^2*(n i:ℝ)^2/((m i-r i*k:ℕ):ℝ) =
        μ*((n i:ℝ)/(q i*√(m i:ℝ)))^2/(1-(r i:ℝ)*k/(m i:ℝ)) := by
      rw [hfc,div_pow,mul_pow,sq_sqrt b1.le]
      field_simp
    have e2 : μ/(q i:ℝ)^2*((N*q i:ℕ):ℝ)*n i/((m i-r i*k:ℕ):ℝ) =
        μ*N*((n i:ℝ)/(q i*√(m i:ℝ)))*(1/√(m i:ℝ))/(1-(r i:ℝ)*k/(m i:ℝ)) := by
      have e3 : μ*N*((n i:ℝ)/(q i*√(m i:ℝ)))*(1/√(m i:ℝ)) =
          μ*N*(n i:ℝ)/(q i*(√(m i:ℝ)*√(m i:ℝ))) := by field_simp
      rw [hfc,e3,b3]
      push_cast
      field_simp
    rw [e1,e2]
  rw [hWe] at hmain
  have h5 : (r i:ℝ)*N/√(m i:ℝ)*(S/N)/W i = (r i:ℝ)*S/W i/√(m i:ℝ) := by field_simp
  rw [h5,lt_div_iff₀ b2] at a3
  exact a3.le.trans ((div_le_iff₀ hW0).mpr hmain)

end

theorem returns_wide {μ h : ℝ} (hh : 0 < h) (hr : h ∈ returns μ) :
    ∃ (k N : ℕ) (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ),
      0 < N ∧ 0 < k ∧ Fits μ P z s ∧ h = (∑ v, Rankings.gain (s v))/N := by
  obtain ⟨k,N,P,z,s,hN,hf,rfl⟩ := hr
  refine ⟨k,N,P,z,s,hN,Nat.pos_of_ne_zero fun hk => ?_,hf,rfl⟩
  subst hk
  simp [Rankings.gain] at hh

/-- Some budget has a return near the full-information curve. -/
theorem share_curve {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ μ > 0, (1-ε)*(2*√(V 0*μ)) < share μ := by
  by_contra hcon
  push Not at hcon
  have hC := value_pos
  have hb : 0 < 1-ε/2 := by linarith
  have h2 : V 0*(1-ε/2)^2 < V 0 := by
    have : (1-ε/2)^2 < 1 := by nlinarith
    nlinarith
  obtain ⟨m,h3,hm⟩ := ((data_lower (by positivity) h2).and (eventually_gt_atTop 0)).exists
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hv : 0 < √(V 0*m) := sqrt_pos.mpr (mul_pos hC hm')
  have h4 : (1-ε)*(2*√(V 0*m)) ∈ dataFactors (tableStats m m) := by
    have hF : 0 ≤ (1-ε)*(2*√(V 0*m)) := mul_nonneg (by linarith) (by positivity)
    refine ⟨hF,fun n hn => ?_⟩
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have h5 : (n:ℝ)*share (m/(n:ℝ)^2) ≤ (1-ε)*(2*√(V 0*m)) := by
      have h6 := mul_le_mul_of_nonneg_left (hcon (m/(n:ℝ)^2) (by positivity)) hn'.le
      refine h6.trans (le_of_eq ?_)
      rw [mul_div_assoc',sqrt_div' _ (by positivity),sqrt_sq hn'.le]
      field_simp
    exact (full_member hn hm h5).2
  have h5 := (h3 _).trans (csInf_le (data_below _) h4)
  have h6 : √(V 0*(1-ε/2)^2*m) = (1-ε/2)*√(V 0*m) := by
    rw [show V 0*(1-ε/2)^2*m = (1-ε/2)^2*(V 0*m) by ring,sqrt_mul (by positivity),sqrt_sq hb.le]
  rw [h6] at h5
  nlinarith

section
variable {ι : Type} {l : Filter ι} {m n d : ι → ℕ} {K : (i : ι) → Set (Ballot (m i) → ℤ)}

/-- The upper bound for all data that contain the tables. -/
theorem sized_data {m n d : ℕ} {K : Set (Ballot m → ℤ)} (hn : 0 < n) (h1 : 1 ≤ d) (hd : d ≤ m)
    (hK : tableStats m d ⊆ K) :
    sizedCost K n ≤ n*share (m/(n:ℝ)^2)+2*(n/2^d) := by
  refine (sized_mono (by omega) hn fun P Q h κ hκ => h κ (hK hκ)).trans
    ((sized_upper hn h1 hd).trans (add_le_add le_rfl (Nat.cast_div_le.trans (le_of_eq ?_))))
  obtain ⟨e,rfl⟩ : ∃ e, d = e+1 := ⟨d-1,by omega⟩
  rw [Nat.add_sub_cancel,pow_succ]
  push_cast
  field_simp

/-- Part (i): the limit at n ~ α√m. -/
theorem population_limit (hm : Tendsto m l atTop) (hd : Tendsto d l atTop)
    (hdm : ∀ᶠ i in l, d i ≤ m i) (hK : ∀ᶠ i in l, tableStats (m i) (d i) ⊆ K i) {α : ℝ}
    (hα : 0 < α) (hn : Tendsto (fun i => (n i:ℝ)/√(m i:ℝ)) l (𝓝 α)) :
    Tendsto (fun i => sizedCost (K i) (n i)/n i) l (𝓝 (share (1/α^2))) := by
  have hμ : 0 < 1/α^2 := by positivity
  have hm0 := hm.eventually_gt_atTop 0
  have hn0 : ∀ᶠ i in l, 0 < n i := by
    filter_upwards [hn.eventually_const_lt hα] with i h
    by_contra h0
    have : n i = 0 := by omega
    rw [this] at h; simp at h
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · rcases lt_or_ge c 0 with h0 | h0
    · filter_upwards [hn0,hm0] with i a1 a2
      exact h0.trans_le (div_nonneg (zero_le_one.trans (sized_one a2 a1 _)) (Nat.cast_nonneg _))
    obtain ⟨h,hmem,hch⟩ := exists_lt_of_lt_csSup (s:=returns (1/α^2)) ⟨_,returns_zero hμ.le⟩ hc
    obtain ⟨k,N,P,z,s,hN,hk,hf,rfl⟩ := returns_wide (h0.trans_lt hch) hmem
    obtain ⟨c',h1,h2⟩ := exists_between hch
    have hlow := hf.lower_limit hμ hN hk hm (q:=fun _ => 1) (.of_forall fun _ => one_pos) hα
      (by field_simp) (by simpa using hn) (c:=α*c') (by gcongr)
    have h3 : Tendsto (fun i => c*((n i:ℝ)/√(m i:ℝ))) l (𝓝 (c*α)) := hn.const_mul c
    have h4 : c*α < α*c' := by rw [mul_comm]; gcongr
    filter_upwards [hlow,hn0,hm0,h3.eventually_lt_const h4] with i a1 a2 a3 a4
    have b1 : 0 < √(m i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr a3)
    rw [lt_div_iff₀ (Nat.cast_pos.mpr a2)]
    refine lt_of_lt_of_le ?_ (a1 (K i))
    rw [mul_div_assoc',div_lt_iff₀ b1] at a4
    exact a4
  · have h1 : Tendsto (fun i => share ((m i:ℝ)/(n i:ℝ)^2)) l (𝓝 (share (1/α^2))) := by
      refine (share_continuous hμ).tendsto.comp ?_
      refine ((hn.pow 2).inv₀ (by positivity)).congr' ?_ |>.trans (by rw [one_div])
      filter_upwards [hm0,hn0] with i a1 a2
      rw [div_pow,sq_sqrt (Nat.cast_nonneg _),inv_div]
    have h2 : Tendsto (fun i => 2*(1/2:ℝ)^(d i)) l (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).comp hd
      simpa using this.const_mul 2
    have h3 := h1.add h2
    rw [add_zero] at h3
    filter_upwards [h3.eventually_lt_const hc,hn0,hd.eventually_ge_atTop 1,hdm,hK]
      with i a1 a2 a3 a4 a5
    have b1 : (0:ℝ) < n i := Nat.cast_pos.mpr a2
    refine lt_of_le_of_lt ?_ a1
    rw [div_le_iff₀ b1]
    refine (sized_data a2 a3 a4 a5).trans (le_of_eq ?_)
    rw [div_pow,one_pow]
    ring

/-- When n/√m diverges, no data allow less than 2√(Cm). -/
theorem many_lower (hm : Tendsto m l atTop) (hn : Tendsto (fun i => (n i:ℝ)/√(m i:ℝ)) l atTop)
    {c : ℝ} (hc : c < 1) : ∀ᶠ i in l, ∀ K : Set (Ballot (m i) → ℤ),
      c*(2*√(V 0*m i)) ≤ sizedCost K (n i) := by
  have hC := value_pos
  obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min (1-c) 1 from lt_min (by linarith) one_pos)
  have h2a := h2.trans_le (min_le_left _ _)
  have h2b := h2.trans_le (min_le_right _ _)
  obtain ⟨μ,hμ,h3⟩ := share_curve h1 h2b
  have hv : 0 < √(V 0*μ) := sqrt_pos.mpr (mul_pos hC hμ)
  obtain ⟨h,hmem,hch⟩ := exists_lt_of_lt_csSup (s:=returns μ) ⟨_,returns_zero hμ.le⟩ h3
  have hpos : 0 < h := lt_of_le_of_lt (mul_nonneg (by linarith) (by positivity)) hch
  obtain ⟨k,N,P,z,s,hN,hk,hf,rfl⟩ := returns_wide hpos hmem
  have hr : 0 < √μ := sqrt_pos.mpr hμ
  have hq0 : Tendsto (fun i => ⌈√μ*((n i:ℝ)/√(m i:ℝ))⌉₊/((n i:ℝ)/√(m i:ℝ))) l (𝓝 (√μ)) :=
    (tendsto_nat_ceil_mul_div_atTop hr.le).comp hn
  have hq : Tendsto (fun i => (n i:ℝ)/(⌈√μ*((n i:ℝ)/√(m i:ℝ))⌉₊*√(m i:ℝ))) l (𝓝 (1/√μ)) := by
    have := hq0.inv₀ hr.ne'
    rw [← one_div] at this
    refine this.congr fun i => ?_
    rw [inv_div,div_div,mul_comm (√(m i:ℝ))]
  have hlow := hf.lower_limit hμ hN hk hm (q:=fun i => ⌈√μ*((n i:ℝ)/√(m i:ℝ))⌉₊)
    (by filter_upwards [hn.eventually_gt_atTop 0] with i a1
        exact Nat.ceil_pos.mpr (mul_pos hr a1)) (β:=1/√μ) (by positivity)
    (by rw [div_pow,sq_sqrt hμ.le]; field_simp) hq (c:=c*(2*√(V 0))) (by
      have e1 : c*(2*√(V 0)) ≤ (1-ε)*(2*√(V 0)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have e2 : (1-ε)*(2*√(V 0)) = 1/√μ*((1-ε)*(2*√(V 0*μ))) := by
        rw [sqrt_mul hC.le]; field_simp
      rw [e2] at e1
      exact e1.trans_lt (mul_lt_mul_of_pos_left hch (by positivity)))
  filter_upwards [hlow] with i a1 K
  refine le_trans (le_of_eq ?_) (a1 K)
  rw [sqrt_mul hC.le]
  ring

theorem curve_scale {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (n:ℝ)*share (m/(n:ℝ)^2) ≤ 2*√(V 0*m) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine (mul_le_mul_of_nonneg_left (share_upper (μ:=m/(n:ℝ)^2) (by positivity)) hn'.le).trans
    (le_of_eq ?_)
  rw [mul_div_assoc',sqrt_div' _ (by positivity),sqrt_sq hn'.le]
  field_simp

/-- Part (ii), first claim: growing order, n/√m → ∞ and n = o(2^d √m). -/
theorem population_middle (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 1 ≤ d i)
    (hdm : ∀ᶠ i in l, d i ≤ m i) (hK : ∀ᶠ i in l, tableStats (m i) (d i) ⊆ K i)
    (hn : Tendsto (fun i => (n i:ℝ)/√(m i:ℝ)) l atTop)
    (hsmall : Tendsto (fun i => (n i:ℝ)/(2^(d i)*√(m i:ℝ))) l (𝓝 0)) :
    Tendsto (fun i => sizedCost (K i) (n i)/(2*√(V 0*m i))) l (𝓝 1) := by
  have hC := value_pos
  have hm0 := hm.eventually_gt_atTop 0
  have hpos {i} (h : 0 < m i) : 0 < 2*√(V 0*m i) :=
    mul_pos two_pos (sqrt_pos.mpr (mul_pos hC (Nat.cast_pos.mpr h)))
  refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
  · obtain ⟨c',h1,h2⟩ := exists_between hc
    filter_upwards [many_lower hm hn h2,hm0] with i a1 a2
    rw [lt_div_iff₀ (hpos a2)]
    exact (mul_lt_mul_of_pos_right h1 (hpos a2)).trans_le (a1 (K i))
  · have hsv : 0 < √(V 0) := sqrt_pos.mpr hC
    have h1 : 0 < (c-1)*√(V 0) := mul_pos (by linarith) hsv
    filter_upwards [hsmall.eventually_lt_const h1,hm0,hd,hdm,hK,hn.eventually_gt_atTop 0]
      with i a1 a2 a3 a4 a5 a6
    have b1 : 0 < √(m i:ℝ) := sqrt_pos.mpr (Nat.cast_pos.mpr a2)
    have b2 : 0 < n i := by
      by_contra h0
      have : n i = 0 := by omega
      rw [this] at a6; simp at a6
    rw [div_lt_iff₀ (hpos a2)]
    refine (sized_data b2 a3 a4 a5).trans_lt ?_
    have b3 := curve_scale a2 b2
    have b4 : (n i:ℝ)/2^(d i) < (c-1)*√(V 0)*√(m i:ℝ) := by
      rw [← div_div,div_lt_iff₀ b1] at a1; exact a1
    have b5 : √(V 0*m i) = √(V 0)*√(m i:ℝ) := sqrt_mul hC.le _
    rw [b5] at b3 ⊢
    nlinarith

/-- At bounded n/√m the cost stays a fixed factor below the full-information value. -/
theorem share_apart {ν : ℝ} (hν : 0 < ν) : ∃ θ, 0 ≤ θ ∧ θ < 2*√(V 0) ∧
    ∀ μ, ν ≤ μ → share μ ≤ θ*√μ := by
  have hC := value_pos
  have hsv : 0 < √(V 0) := sqrt_pos.mpr hC
  set M := max ν (1/V 0)
  have hne : (Set.Icc ν M).Nonempty := ⟨ν,le_rfl,le_max_left _ _⟩
  have hcont : ContinuousOn (fun μ => share μ/√μ) (Set.Icc ν M) := fun μ hμ =>
    ((share_continuous (hν.trans_le hμ.1)).div continuous_sqrt.continuousAt
      (sqrt_pos.mpr (hν.trans_le hμ.1)).ne').continuousWithinAt
  obtain ⟨μ₀,h0,hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hμ₀ := hν.trans_le h0.1
  have hlt : share μ₀/√μ₀ < 2*√(V 0) := by
    rw [div_lt_iff₀ (sqrt_pos.mpr hμ₀),mul_assoc,← sqrt_mul hC.le]
    exact share_lt hμ₀
  refine ⟨max (share μ₀/√μ₀) √(V 0),le_max_of_le_right hsv.le,max_lt hlt (by linarith),
    fun μ hμ => ?_⟩
  have hμ' := hν.trans_le hμ
  have hs := sqrt_pos.mpr hμ'
  rcases le_or_gt μ M with h1 | h1
  · rw [← div_le_iff₀ hs]
    exact (hmax ⟨hμ,h1⟩).trans (le_max_left _ _)
  · refine (share_one hμ'.le).trans ?_
    have h2 : 1/V 0 < μ := (le_max_right _ _).trans_lt h1
    have h3 : 1 ≤ √(V 0)*√μ := by
      rw [← sqrt_mul hC.le,one_le_sqrt]
      rw [div_lt_iff₀ hC] at h2; linarith
    exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le)

/-- Part (ii), second claim: at orders far above √log m the electorate only has to be much
larger than √m. -/
theorem population_iff (hm : Tendsto m l atTop)
    (hd : Tendsto (fun i => (d i:ℝ)/√(log (m i))) l atTop) (hdm : ∀ᶠ i in l, d i ≤ m i)
    (hK : ∀ᶠ i in l, tableStats (m i) (d i) ⊆ K i) (hn0 : ∀ᶠ i in l, 0 < n i) :
    Tendsto (fun i => sizedCost (K i) (n i)/(2*√(V 0*m i))) l (𝓝 1) ↔
      Tendsto (fun i => (n i:ℝ)/√(m i:ℝ)) l atTop := by
  have hC := value_pos
  have hsv : 0 < √(V 0) := sqrt_pos.mpr hC
  have hm0 := hm.eventually_gt_atTop 0
  have hpos {i} (h : 0 < m i) : 0 < 2*√(V 0*m i) :=
    mul_pos two_pos (sqrt_pos.mpr (mul_pos hC (Nat.cast_pos.mpr h)))
  have hdtop : Tendsto d l atTop := by
    have hL : Tendsto (fun i => log (m i:ℝ)) l atTop := tendsto_log_atTop.comp (Rare.real_top hm)
    refine tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' l ?_ hd)
    filter_upwards [hL.eventually_ge_atTop 1] with i a1
    exact div_le_self (Nat.cast_nonneg _) (one_le_sqrt.mpr a1)
  have hd1 := hdtop.eventually_ge_atTop 1
  constructor
  · intro h
    by_contra hcon
    rw [tendsto_atTop] at hcon
    push Not at hcon
    obtain ⟨b,hb⟩ := hcon
    set b' := max b 1
    have hb' : 0 < b' := lt_max_of_lt_right one_pos
    obtain ⟨θ,hθ0,hθ,hshare⟩ := share_apart (ν:=1/b'^2) (by positivity)
    set c := θ/(2*√(V 0))
    have hc : c < 1 := (div_lt_one (by positivity)).mpr hθ
    have h2 : Tendsto (fun i => 2*(1/2:ℝ)^(d i)) l (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
        (by norm_num)).comp hdtop
      simpa using this.const_mul 2
    have h3 : 0 < (1-c)/2*(2*√(V 0))/b' := by
      have : 0 < 1-c := by linarith
      positivity
    have hall := (h.eventually_const_lt (show (1+c)/2 < 1 by linarith)).and
      ((h2.eventually_lt_const h3).and (hm0.and (hd1.and (hdm.and (hK.and hn0)))))
    obtain ⟨i,a0,a1,a2,a3,a4,a5,a6,a7⟩ := (hb.and_eventually hall).exists
    have b1 : (0:ℝ) < m i := Nat.cast_pos.mpr a3
    have b2 := sqrt_pos.mpr b1
    have b3 : (0:ℝ) < n i := Nat.cast_pos.mpr a7
    have b4 : (n i:ℝ) ≤ b'*√(m i:ℝ) := by
      rw [div_lt_iff₀ b2] at a0
      exact a0.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) b2.le)
    have b5 : 1/b'^2 ≤ (m i:ℝ)/(n i:ℝ)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (n i:ℝ)^2 ≤ (b'*√(m i:ℝ))^2 := by gcongr
      rw [mul_pow,sq_sqrt b1.le] at this
      linarith
    have b6 : (n i:ℝ)*share ((m i:ℝ)/(n i:ℝ)^2) ≤ θ*√(m i:ℝ) := by
      refine (mul_le_mul_of_nonneg_left (hshare _ b5) b3.le).trans (le_of_eq ?_)
      rw [sqrt_div' _ (by positivity),sqrt_sq b3.le]
      field_simp
    have b7 := sized_data a7 a4 a5 a6
    have b8 : 2*((n i:ℝ)/2^(d i)) < (1-c)/2*(2*√(V 0))*√(m i:ℝ) := by
      calc 2*((n i:ℝ)/2^(d i)) = n i*(2*(1/2:ℝ)^(d i)) := by rw [div_pow,one_pow]; ring
        _ ≤ b'*√(m i:ℝ)*(2*(1/2:ℝ)^(d i)) := by gcongr
        _ < b'*√(m i:ℝ)*((1-c)/2*(2*√(V 0))/b') := by gcongr
        _ = _ := by field_simp
    rw [lt_div_iff₀ (hpos a3),sqrt_mul hC.le] at a1
    have b9 : θ = c*(2*√(V 0)) := (div_mul_cancel₀ _ (by positivity)).symm
    rw [b9] at b6
    nlinarith
  · intro h
    have hup := (Degree.table_iff hm (hd1.mono fun _ h => h) hdm).mpr hd
    refine tendsto_order.mpr ⟨fun c hc => ?_,fun c hc => ?_⟩
    · obtain ⟨c',h1,h2⟩ := exists_between hc
      filter_upwards [many_lower hm h h2,hm0] with i a1 a2
      rw [lt_div_iff₀ (hpos a2)]
      exact (mul_lt_mul_of_pos_right h1 (hpos a2)).trans_le (a1 (K i))
    · filter_upwards [hup.eventually_lt_const hc,hm0,hn0,hK] with i a1 a2 a3 a4
      refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (hpos a2).le) a1
      exact (sized_mono a2 a3 fun P Q h κ hκ => h κ (a4 hκ)).trans (sized_le a2 a3)

end

#print axioms JointRanks.Templates.population_limit
#print axioms JointRanks.Templates.population_middle
#print axioms JointRanks.Templates.population_iff
end JointRanks.Templates
