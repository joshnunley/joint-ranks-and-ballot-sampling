import GapBound

/-! The copied elections for a large number of names. The number of copies grows
like √m, and all rounding errors vanish. -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real Filter Topology JointRanks.Reading
variable {r : ℕ} {Ω : Type} [Fintype Ω] {own : Fin r → Ω → Bool}
  {p : Bool → Ω → ℝ} {X : Bool → Fin r → ℝ} {Y ν : Fin r → ℝ}

/-- Weight of the rivals per copy. -/
def load (X : Bool → Fin r → ℝ) (Y ν : Fin r → ℝ) : ℝ := mix (fun b => ∑ i, X b i) + ∑ i, ν i * Y i

theorem mix_mono {φ ψ : Bool → ℝ} (h : ∀ b, φ b ≤ ψ b) : mix φ ≤ mix ψ := by
  unfold mix; linarith [h true,h false]

theorem mix_nonneg {φ : Bool → ℝ} (h : ∀ b, 0 ≤ φ b) : 0 ≤ mix φ := by
  unfold mix; linarith [h true,h false]

theorem mix_add (φ ψ : Bool → ℝ) : mix (fun b => φ b + ψ b) = mix φ + mix ψ := by
  unfold mix; ring

theorem mix_mul (a : ℝ) (φ : Bool → ℝ) : mix (fun b => φ b * a) = mix φ * a := by
  unfold mix; ring

theorem gap_limit (hp : ∀ b ω, 0 ≤ p b ω) (hm : ∀ ω, p false ω ≤ p true ω)
    (h1 : 1 ≤ mass p false) (hq : ∀ b ω, ∃ q : ℚ, (q:ℝ) = p b ω) (hX : ∀ b i, 0 ≤ X b i)
    (hY : ∀ i, 0 ≤ Y i) (hν : ∀ i, 0 < ν i) {J : Fin r} {μ θ t B : ℝ} (hμ : 0 ≤ μ) (_ht0 : 0 ≤ t)
    (hd : ∀ b i, (∑ ω, if own i ω then p b ω * path X Y own b i ω else 0) ≤
      1 + if i = J then tilt μ θ b else 0)
    (hl : ∀ i, mix (fun b => ∑ ω, if own i ω then 0 else p b ω * path X Y own b i ω) ≤ ν i)
    (hM : 0 < mix (mass p) * load X Y ν)
    (ht : t * (mass p true - mass p false) * √(mix (mass p) * load X Y ν) < θ)
    (hB : B * √(mix (mass p) * load X Y ν) < mix fun b => ∑ ω, p b ω * path X Y own b 0 ω) :
    ∀ᶠ m : ℕ in atTop, ∀ T (limit : Asked T m → Prop), limit (fun _ => ∅) → (T:ℝ) ≤ t*√m →
      B*√m ≤ distortion T m limit := by
  set S := √(mix (mass p) * load X Y ν) with hS
  have hS0 : 0 < S := sqrt_pos.mpr hM
  have hSS : S*S = mix (mass p) * load X Y ν := mul_self_sqrt hM.le
  set Γ := mix fun b => ∑ ω, p b ω * path X Y own b 0 ω with hΓ
  set c := mass p true - mass p false with hc
  have hP (b) : 1 ≤ mass p b := by
    cases b
    · exact h1
    · exact h1.trans (sum_le_sum fun ω _ => hm ω)
  have hc0 : 0 ≤ c := by
    have : mass p false ≤ mass p true := sum_le_sum fun ω _ => hm ω
    linarith
  -- the number of copies per √m
  obtain ⟨a,ha0,ha1,ha2,ha3⟩ : ∃ a : ℝ, 0 < a ∧ a*S < 1 ∧ B < a*Γ ∧ t*c < θ*a := by
    have e1 : ∀ᶠ a in 𝓝[<] (1/S), 0 < a :=
      nhdsWithin_le_nhds (lt_mem_nhds (by positivity))
    have e2 : ∀ᶠ a in 𝓝[<] (1/S), a*S < 1 := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (lt_div_iff₀ hS0).mp ha
    have e3 : ∀ᶠ a in 𝓝[<] (1/S), B < a*Γ := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f:=fun _ => B) (by fun_prop)
        (by fun_prop) ?_)
      rw [one_div_mul_eq_div,lt_div_iff₀ hS0]; exact hB
    have e4 : ∀ᶠ a in 𝓝[<] (1/S), t*c < θ*a := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f:=fun _ => t*c) (by fun_prop)
        (by fun_prop) ?_)
      rw [mul_one_div,lt_div_iff₀ hS0]; exact ht
    obtain ⟨a,h⟩ := (e1.and (e2.and (e3.and e4))).exists
    exact ⟨a,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  let y (m : ℕ) : ℝ := √(m:ℝ)
  let G (m : ℕ) : ℕ := ⌊a * y m⌋₊
  let ℓ (m : ℕ) (i : Fin r) : ℕ := ⌈ν i * G m⌉₊
  let N (m : ℕ) : ℕ := ∑ i, (G m + ℓ m i)
  let f (m : ℕ) : ℕ := m - N m
  have hy : Tendsto y atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hGy : Tendsto (fun m => (G m:ℝ)/y m) atTop (𝓝 a) :=
    (tendsto_nat_floor_mul_div_atTop ha0.le).comp hy
  have hGt : Tendsto (fun m => (G m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (hy.const_mul_atTop ha0))
  have hℓG (i) : Tendsto (fun m => (ℓ m i:ℝ)/G m) atTop (𝓝 (ν i)) :=
    (tendsto_nat_ceil_mul_div_atTop (hν i).le).comp hGt
  have hyi : Tendsto (fun m => 1/y m) atTop (𝓝 0) := by
    simp only [one_div]; exact tendsto_inv_atTop_zero.comp hy
  have hGi : Tendsto (fun m => 1/√(G m:ℝ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hGt)
  have hNG : Tendsto (fun m => (N m:ℝ)/G m) atTop (𝓝 (∑ i, (1+ν i))) := by
    have h : Tendsto (fun m => ∑ i, (1+(ℓ m i:ℝ)/G m)) atTop (𝓝 (∑ i, (1+ν i))) :=
      tendsto_finsetSum _ fun i _ => (hℓG i).const_add 1
    refine h.congr' ?_
    filter_upwards [hGt.eventually (eventually_gt_atTop 0)] with m hG
    simp only [N]
    push_cast
    rw [sum_div]
    exact sum_congr rfl fun i _ => by field_simp
  have hNy : Tendsto (fun m => (N m:ℝ)/m) atTop (𝓝 0) := by
    have h := (hNG.mul hGy).mul hyi
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hGt.eventually (eventually_gt_atTop 0),hy.eventually (eventually_gt_atTop 0)]
      with m hG hy0
    have hyy : y m*y m = m := mul_self_sqrt (Nat.cast_nonneg m)
    rw [← hyy]; field_simp
  have hNm : ∀ᶠ m in atTop, N m < m := by
    filter_upwards [hNy.eventually_lt_const one_pos,eventually_gt_atTop 0] with m h h0
    rw [div_lt_one (Nat.cast_pos.mpr h0)] at h
    exact_mod_cast h
  have hfm : Tendsto (fun m => ((r+f m:ℕ):ℝ)/m) atTop (𝓝 1) := by
    have h : Tendsto (fun m : ℕ => (r:ℝ)*(1/(m:ℝ)) + (1 - (N m:ℝ)/m)) atTop
        (𝓝 ((r:ℝ)*0 + (1-0))) :=
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul _).add (hNy.const_sub 1)
    rw [mul_zero,zero_add,sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hNm,eventually_gt_atTop 0] with m h h0
    have h0' : (0:ℝ) < m := Nat.cast_pos.mpr h0
    have : ((r+f m:ℕ):ℝ) = r + (m - N m) := by
      simp only [f]; rw [Nat.cast_add,Nat.cast_sub h.le]
    rw [this]; field_simp
  -- weight of the rivals
  let A : ℝ := ∑ i, (X false i + X true i)
  let W (m : ℕ) : ℝ := ∑ i, ℓ m i * Y i
  have hWG : Tendsto (fun m => W m/G m) atTop (𝓝 (∑ i, ν i * Y i)) := by
    have h : Tendsto (fun m => ∑ i, (ℓ m i:ℝ)/G m * Y i) atTop (𝓝 (∑ i, ν i * Y i)) :=
      tendsto_finsetSum _ fun i _ => (hℓG i).mul_const _
    refine h.congr fun m => ?_
    simp only [W]
    rw [sum_div]
    exact sum_congr rfl fun i _ => by ring
  let h (m : ℕ) : ℝ := (G m * A + W m)/((r+f m:ℕ):ℝ)
  have hh : Tendsto h atTop (𝓝 0) := by
    have h2 := ((((hWG.const_add A).mul hGy).mul hyi).div hfm one_ne_zero)
    rw [mul_zero,zero_div] at h2
    refine h2.congr' ?_
    filter_upwards [hGt.eventually (eventually_gt_atTop 0),hy.eventually (eventually_gt_atTop 0),
      hNm] with m hG hy0 hNm
    have hyy : y m*y m = m := mul_self_sqrt (Nat.cast_nonneg m)
    have hr : (0:ℝ) < ((r+f m:ℕ):ℝ) := Nat.cast_pos.mpr (by simp only [f]; omega)
    simp only [h,Pi.div_apply]
    rw [← hyy]; field_simp
  let K : ℝ := mass p true + mass p false + ∑ i, mix (mass p)/ν i
  let u (m : ℕ) : ℝ := 1 + h m * K
  have hu : Tendsto u atTop (𝓝 1) := by simpa using (hh.mul_const K).const_add 1
  have e1 : ∀ᶠ m in atTop, (G m:ℝ) * mix (mass p) * (G m * mix (fun b => ∑ i, X b i) + W m) ≤
      ((r+f m:ℕ):ℝ) := by
    have h2 := ((hGy.mul hGy).mul_const (mix (mass p))).mul
      (hWG.const_add (mix fun b => ∑ i, X b i))
    have h3 : a*a*mix (mass p) * (mix (fun b => ∑ i, X b i) + ∑ i, ν i * Y i) < 1 := by
      calc _ = (a*S)*(a*S) := by rw [show a*S*(a*S) = a*a*(S*S) by ring,hSS]; unfold load; ring
        _ < 1 := by nlinarith [mul_pos ha0 hS0]
    filter_upwards [h2.eventually_lt hfm h3,hy.eventually (eventually_gt_atTop 0),
      hGt.eventually (eventually_gt_atTop 0)] with m h hy0 hG
    have hyy : y m*y m = m := mul_self_sqrt (Nat.cast_nonneg m)
    have hm0 : (0:ℝ) < m := by rw [← hyy]; positivity
    rw [lt_div_iff₀ hm0] at h
    refine le_of_eq_of_le ?_ h.le
    rw [← hyy]; field_simp
  have e2 : ∀ᶠ m in atTop, t*c/((G m:ℝ)/y m) < θ := by
    refine ((tendsto_const_nhds (x:=t*c)).div hGy ha0.ne').eventually_lt_const ?_
    rwa [div_lt_iff₀ ha0]
  have e3 : ∀ᶠ m in atTop, B < (G m:ℝ)/y m * ((1-1/√(G m:ℝ))*Γ)/(u m*(1+3*(1/√(G m:ℝ)))) := by
    have h2 := (hGy.mul ((hGi.const_sub 1).mul_const Γ)).div
      (hu.mul ((hGi.const_mul 3).const_add 1)) (by norm_num)
    refine h2.eventually_const_lt ?_
    simpa using ha2
  filter_upwards [e1,e2,e3,hNm,hGt.eventually (eventually_ge_atTop (c+1)),
    hy.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with m e1 e2 e3 hNm hG1 hy0 hm0
    T limit h0 hT
  have hGr : (0:ℝ) < G m := by linarith
  have hG : 0 < G m := Nat.cast_pos.mp hGr
  have hℓ (i) : 0 < ℓ m i := Nat.ceil_pos.mpr (mul_pos (hν i) hGr)
  have hℓ2 (i) : ν i * G m ≤ ℓ m i := Nat.le_ceil _
  have hf0 : 0 < f m := Nat.sub_pos_of_lt hNm
  have hr0 : (0:ℝ) < ((r+f m:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hA0 : 0 ≤ A := sum_nonneg fun i _ => add_nonneg (hX _ _) (hX _ _)
  have hW0 : 0 ≤ W m := sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (hY i)
  have hhm : 0 ≤ h m := div_nonneg (add_nonneg (mul_nonneg hGr.le hA0) hW0) hr0.le
  have hmP : 0 ≤ mix (mass p) := mix_nonneg fun b => by linarith [hP b]
  have hKi (i) : 0 ≤ mix (mass p)/ν i := div_nonneg hmP (hν i).le
  have hKs : 0 ≤ ∑ i, mix (mass p)/ν i := sum_nonneg fun i _ => hKi i
  have hK0 : 0 ≤ K := by simp only [K]; linarith [hP true,hP false]
  have hu1 : 1 ≤ u m := by simp only [u]; linarith [mul_nonneg hhm hK0]
  have hu0 : 0 < u m := by linarith
  have hcard : Fintype.card (Name (sizes (G m) (ℓ m)) (f m)) = m := by
    simp only [Name,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,sizes]
    change N m + (m - N m) = m
    omega
  have hown (b : Bool) (i : Fin r) (F : Ω → ℝ) :
      (∑ ω, if own i ω then p b ω * (F ω + h m) else 0) ≤
        (∑ ω, if own i ω then p b ω * F ω else 0) + mass p b * h m := by
    unfold mass
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have := mul_nonneg (hp b ω) hhm
    split <;> linarith
  have hoff (b : Bool) (i : Fin r) (F : Ω → ℝ) :
      (∑ ω, if own i ω then 0 else p b ω * (F ω + h m)) ≤
        (∑ ω, if own i ω then 0 else p b ω * F ω) + mass p b * h m := by
    unfold mass
    rw [sum_mul,← sum_add_distrib]
    refine sum_le_sum fun ω _ => ?_
    have := mul_nonneg (hp b ω) hhm
    split <;> linarith
  have main := gap_finite (T:=T) (limit:=limit) (f:=f m) (own:=own) (J:=J) (μ:=μ) (θ:=θ) (u:=u m)
    (h:=h m) hG hℓ hp hm h1 hq hX hY hμ hu0 (by change c ≤ _; linarith) ?_ ?_ ?_ ?_ ?_ hf0
    (Fintype.equivFinOfCardEq hcard) h0
  · change _ ≤ _ at main
    rw [lt_div_iff₀ (by positivity)] at e3
    have h3 : (0:ℝ) < u m*(1+3/√(G m:ℝ)) := by positivity
    rw [← div_le_iff₀ h3] at main
    refine le_trans ?_ main
    rw [le_div_iff₀ h3]
    have := mul_le_mul_of_nonneg_right e3.le hy0.le
    calc _ = B*(u m*(1+3*(1/√(G m:ℝ))))*y m := by change B*y m*_ = _; ring
      _ ≤ _ := this
      _ = _ := by
        change _ = (G m:ℝ)*((1-1/√(G m:ℝ))*Γ)
        field_simp
  · rw [div_div_eq_mul_div,div_lt_iff₀ hGr] at e2
    rw [← mul_div_assoc,div_le_iff₀ hGr]
    refine le_trans ?_ e2.le
    calc _ ≤ t*y m*c := mul_le_mul_of_nonneg_right hT hc0
      _ = _ := by ring
  · intro b i
    refine (hown b i _).trans ?_
    have h2 := hd b i
    have h3 : mass p b * h m ≤ h m * K := by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ hhm
      simp only [K]
      cases b <;> linarith [hP true,hP false]
    simp only [u]; linarith
  · intro i
    have h2 : mix (fun b => ∑ ω, if own i ω then 0 else p b ω * (path X Y own b i ω + h m)) ≤
        ν i + mix (mass p) * h m := by
      refine (mix_mono fun b => hoff b i _).trans ?_
      rw [mix_add,mix_mul]
      linarith [hl i]
    have h3 : mix (mass p) * h m ≤ ν i * (h m * K) := by
      have h4 : mix (mass p)/ν i ≤ K := by
        have := single_le_sum (f:=fun i => mix (mass p)/ν i) (fun i _ => hKi i) (mem_univ i)
        simp only [K]; linarith [hP true,hP false]
      rw [div_le_iff₀ (hν i)] at h4
      have := mul_le_mul_of_nonneg_right h4 hhm
      linarith
    calc _ ≤ (G m:ℝ) * (ν i * u m) := by
          refine mul_le_mul_of_nonneg_left (h2.trans ?_) hGr.le
          simp only [u]; linarith
      _ = u m * (ν i * G m) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hℓ2 i) hu0.le
  · exact e1.trans (le_mul_of_one_le_left hr0.le hu1)
  · intro ξ
    refine div_le_div_of_nonneg_right (add_le_add_left ?_ _) hr0.le
    refine mul_le_mul_of_nonneg_left ?_ hGr.le
    unfold mean
    rw [div_le_iff₀ hGr]
    calc _ ≤ ∑ _g : Fin (G m), A := sum_le_sum fun g _ => sum_le_sum fun i _ => by
          cases ξ g <;> linarith [hX true i,hX false i]
      _ = _ := by simp [mul_comm]

theorem rational_above {δ : ℝ} (hδ : 0 < δ) : ∃ R : ℝ → ℝ, R 0 = 0 ∧ ∀ v, 0 ≤ v →
    v ≤ R v ∧ R v ≤ (1+δ)*v ∧ ∃ q : ℚ, (q:ℝ) = R v := by
  have h (v : ℝ) (hv : 0 < v) : ∃ q : ℚ, v < q ∧ (q:ℝ) < (1+δ)*v :=
    exists_rat_btwn (by nlinarith)
  choose! q hq using h
  refine ⟨fun v => if 0 < v then q v else 0,by simp,fun v hv => ?_⟩
  rcases hv.eq_or_lt with h0 | h0
  · rw [← h0]; exact ⟨by simp,by simp,0,by simp⟩
  · simp only [h0,if_true]
    exact ⟨(hq v h0).1.le,(hq v h0).2.le,_,rfl⟩

/-- The same bound for real masses. -/
theorem gap_real (hp : ∀ b ω, 0 ≤ p b ω) (hm : ∀ ω, p false ω = p true ω ∨ p false ω = 0)
    (h1 : 1 ≤ mass p false) (hX : ∀ b i, 0 ≤ X b i)
    (hY : ∀ i, 0 ≤ Y i) (hν : ∀ i, 0 < ν i) {J : Fin r} {μ θ t B : ℝ} (hμ : 0 ≤ μ) (ht0 : 0 ≤ t)
    (hB0 : 0 ≤ B)
    (hd : ∀ b i, (∑ ω, if own i ω then p b ω * path X Y own b i ω else 0) ≤
      1 + if i = J then tilt μ θ b else 0)
    (hl : ∀ i, mix (fun b => ∑ ω, if own i ω then 0 else p b ω * path X Y own b i ω) ≤ ν i)
    (hM : 0 < load X Y ν)
    (ht : t * (mass p true - mass p false) * √(mix (mass p) * load X Y ν) < θ)
    (hB : B * √(mix (mass p) * load X Y ν) < mix fun b => ∑ ω, p b ω * path X Y own b 0 ω) :
    ∀ᶠ m : ℕ in atTop, ∀ T (limit : Asked T m → Prop), limit (fun _ => ∅) → (T:ℝ) ≤ t*√m →
      B*√m ≤ distortion T m limit := by
  set S := √(mix (mass p) * load X Y ν) with hS
  have hS0 : 0 ≤ S := sqrt_nonneg _
  set Γ := mix fun b => ∑ ω, p b ω * path X Y own b 0 ω with hΓ
  obtain ⟨δ,hδ,e1,e2⟩ : ∃ δ : ℝ, 0 < δ ∧ t*((1+δ)*mass p true - mass p false)*S < θ ∧
      B*S*(1+δ) < Γ := by
    have e1 : ∀ᶠ δ in 𝓝[>] (0:ℝ), t*((1+δ)*mass p true - mass p false)*S < θ := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (g:=fun _ => θ) (by fun_prop)
        (by fun_prop) ?_)
      simpa using ht
    have e2 : ∀ᶠ δ in 𝓝[>] (0:ℝ), B*S*(1+δ) < Γ := by
      refine nhdsWithin_le_nhds (ContinuousAt.eventually_lt (g:=fun _ => Γ) (by fun_prop)
        (by fun_prop) ?_)
      simpa using hB
    have e0 : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ,h⟩ := (e0.and (e1.and e2)).exists
    exact ⟨δ,h.1,h.2.1,h.2.2⟩
  obtain ⟨R,hR0,hR⟩ := rational_above hδ
  have hD : 0 < 1+δ := by linarith
  let p' (b : Bool) (ω : Ω) : ℝ := R (p b ω)
  let X' (b : Bool) (i : Fin r) : ℝ := X b i/(1+δ)
  let Y' (i : Fin r) : ℝ := Y i/(1+δ)
  have hR1 (b ω) : p b ω ≤ p' b ω := (hR _ (hp b ω)).1
  have hR2 (b ω) : p' b ω ≤ (1+δ)*p b ω := (hR _ (hp b ω)).2.1
  have hpath (b i ω) : path X' Y' own b i ω = path X Y own b i ω/(1+δ) := by
    unfold path
    rw [sum_div]
    refine sum_congr rfl fun j _ => ?_
    split
    · split <;> simp only [X',Y'] <;> ring
    · simp
  have hpp (b i ω) : p' b ω * path X' Y' own b i ω ≤ p b ω * path X Y own b i ω := by
    rw [hpath,← mul_div_assoc,div_le_iff₀ hD]
    calc _ ≤ ((1+δ)*p b ω) * path X Y own b i ω :=
          mul_le_mul_of_nonneg_right (hR2 b ω) (path_nonneg hX hY _ _ _)
      _ = _ := by ring
  have hM1 (b) : mass p b ≤ mass p' b := sum_le_sum fun ω _ => hR1 b ω
  have hM2 (b) : mass p' b ≤ (1+δ)*mass p b := by
    unfold mass; rw [mul_sum]; exact sum_le_sum fun ω _ => hR2 b ω
  have hm' (ω) : p' false ω ≤ p' true ω := by
    rcases hm ω with h | h
    · simp only [p',h]; exact le_rfl
    · simp only [p',h,hR0]; exact (hp _ _).trans (hR1 _ _)
  have hload : load X' Y' ν = load X Y ν/(1+δ) := by
    have h3 (b) : ∑ i, X' b i = (∑ i, X b i) * (1/(1+δ)) := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by simp only [X']; ring
    have h4 : ∑ i, ν i * Y' i = (∑ i, ν i * Y i) * (1/(1+δ)) := by
      rw [sum_mul]; exact sum_congr rfl fun i _ => by simp only [Y']; ring
    unfold load
    simp only [h3]
    rw [mix_mul,h4]; ring
  have hZ1 : 1 ≤ mix (mass p) := by
    have : mass p false ≤ mass p true := sum_le_sum fun ω _ => by
      rcases hm ω with h | h
      · exact h.le
      · rw [h]; exact hp _ _
    unfold mix; linarith
  have hZ2 : mix (mass p) ≤ mix (mass p') := mix_mono hM1
  have hZ3 : mix (mass p') ≤ mix (mass p) * (1+δ) := by
    rw [← mix_mul]; exact mix_mono fun b => (hM2 b).trans_eq (mul_comm _ _)
  have hZM : mix (mass p') * load X' Y' ν ≤ mix (mass p) * load X Y ν := by
    rw [hload,← mul_div_assoc,div_le_iff₀ hD]
    calc _ ≤ mix (mass p) * (1+δ) * load X Y ν := mul_le_mul_of_nonneg_right hZ3 hM.le
      _ = _ := by ring
  have hSS : √(mix (mass p') * load X' Y' ν) ≤ S := sqrt_le_sqrt hZM
  refine gap_limit (p:=p') (X:=X') (Y:=Y') (own:=own) (J:=J) (μ:=μ) (θ:=θ)
    (fun b ω => (hp b ω).trans (hR1 b ω)) hm' (h1.trans (hM1 _)) (fun b ω => (hR _ (hp b ω)).2.2)
    (fun b i => div_nonneg (hX b i) hD.le) (fun i => div_nonneg (hY i) hD.le) hν hμ ht0
    (fun b i => (sum_le_sum fun ω _ => ?_).trans (hd b i))
    (fun i => (mix_mono fun b => sum_le_sum fun ω _ => ?_).trans (hl i)) ?_ ?_ ?_
  · split; exacts [hpp b _ ω,le_rfl]
  · split; exacts [le_rfl,hpp b _ ω]
  · rw [hload]
    exact mul_pos (by linarith) (div_pos hM hD)
  · refine lt_of_le_of_lt ?_ e1
    have h5 : mass p' true - mass p' false ≤ (1+δ)*mass p true - mass p false := by
      linarith [hM1 false,hM2 true]
    have h6 : 0 ≤ mass p' true - mass p' false := sub_nonneg.mpr (sum_le_sum fun ω _ => hm' ω)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h5 ht0) hSS (sqrt_nonneg _)
      (mul_nonneg ht0 (h6.trans h5))
  · have h7 : Γ/(1+δ) ≤ mix fun b => ∑ ω, p' b ω * path X' Y' own b 0 ω := by
      rw [div_eq_mul_one_div,hΓ,← mix_mul]
      refine mix_mono fun b => ?_
      rw [sum_mul]
      refine sum_le_sum fun ω _ => ?_
      rw [hpath]
      calc _ = p b ω * (path X Y own b 0 ω/(1+δ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hR1 b ω) (div_nonneg (path_nonneg hX hY _ _ _) hD.le)
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hSS hB0) (lt_of_lt_of_le ?_ h7)
    rwa [lt_div_iff₀ hD]

#print axioms JointRanks.Rankings.gap_limit
#print axioms JointRanks.Rankings.gap_real
end JointRanks.Rankings
