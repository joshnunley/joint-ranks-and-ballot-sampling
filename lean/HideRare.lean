import RareLottery
import HideMoment
import HideWelfare
import Mathlib.Analysis.MeanInequalitiesPow

/-! The welfare bound when the likelihood ratio on a ballot has a small second moment. -/
noncomputable section
namespace JointRanks.Hide
open Finset Equiv JointRanks.Reading JointRanks.Rare
open JointRanks.Rankings (Voter later gain later_nonneg)
variable {r L o b m d T : ℕ} {k : Fin r → ℕ} {P α : ℕ → ℕ → ℝ} {A : Finset (Fin L)}

/-- Weights that vanish on more than d names are steady for the whole block. -/
theorem short_steady {P' α' : ℕ → ℕ → ℝ} (h : Flags d P' α') {a : Fin L} (ha : a ∈ A)
    (hA : d < A.card) (hB : d ≤ Aᶜ.card) : Steady b (favorW d P' α' A a) where
  nonneg := favor_nonneg h ha
  step N _ := by
    rcases lt_or_ge N.card d with h1 | h1
    · exact (favor_step h ha hA hB h1).le
    · refine (sum_eq_zero fun c hc => ?_).trans_le (favor_nonneg h ha N)
      unfold favorW
      rw [if_neg]
      rw [card_insert_of_notMem (mem_sdiff.mp hc).2]
      omega

theorem flat_falls (e : Cand k L o ≃ Fin m) (hk : ∀ i, 0 < k i) (hbL : b ≤ L)
    {w : Finset (Fin L) → ℝ} (hw : Steady b w) (h1 : w ∅ ≤ 1) :
    Falls d (blend (k:=k) e b (flatRow b w)) := by
  have h0 (E) : 0 ≤ flatRow b w E := flatRow_nonneg hw.nonneg E
  have hs (E i) : ∑ c, flatRow b w (insert (i,c) E) ≤ flatRow b w E := by
    have := flat_steady (T:=1) hbL (fun _ => hw) (fun _ => E) 0 i
    simpa [flatWeight,grow] using this
  exact {
    nonneg := blend_nonneg e h0
    start := by rw [blend_empty e hk]; exact (flatRow_empty _).trans_le h1
    step := fun E p _ => blend_step e h0 hs E p }

theorem flat_power {V F M : Finset (Fin L) → ℝ} {Z : ℝ} {n : ℕ}
    (h : ∀ N, N.card ≤ d → V N^(n+1) ≤ F N^n*(Z*M N)) {E : Entries (Fin L)} (hE : E.card ≤ d) :
    flatRow b V E^(n+1) ≤ flatRow b F E^n*(Z*flatRow b M E) := by
  unfold flatRow
  split
  · have hcut : (names (cut b E)).card ≤ d :=
      (card_image_le.trans (card_filter_le _ _)).trans hE
    have h1 := h _ hcut
    set D := falling L (deep b E).card
    have hD : 0 ≤ D := falling_nonneg _ _
    rw [div_pow,div_pow,← mul_div_assoc,div_mul_div_comm,← pow_succ]
    exact div_le_div_of_nonneg_right h1 (pow_nonneg hD _)
  · simp

/-- Averages keep a moment bound. -/
theorem average_power {ι : Type} [Fintype ι] {w v f u : ι → ℝ} {n : ℕ} (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, 0 ≤ v i) (hf : ∀ i, 0 ≤ f i) (hu : ∀ i, 0 ≤ u i)
    (h : ∀ i, v i^(n+1) ≤ f i^n*u i) :
    (∑ i, w i*v i)^(n+1) ≤ (∑ i, w i*f i)^n*∑ i, w i*u i := by
  rcases n.eq_zero_or_pos with hn | hn
  · subst hn
    simp only [zero_add,pow_one,pow_zero,one_mul] at h ⊢
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)
  have hz {i} (h3 : f i = 0) : v i = 0 := by
    have h4 := h i
    rw [h3,zero_pow hn.ne',zero_mul] at h4
    by_contra h6
    exact absurd h4 (not_le.mpr (pow_pos (lt_of_le_of_ne (hv i) (Ne.symm h6)) _))
  set F := ∑ i, w i*f i with hF
  have hU : 0 ≤ ∑ i, w i*u i := sum_nonneg fun i _ => mul_nonneg (hw i) (hu i)
  have hF0 : 0 ≤ F := sum_nonneg fun i _ => mul_nonneg (hw i) (hf i)
  rcases hF0.eq_or_lt with h0 | h0
  · have h1 (i) : w i*v i = 0 := by
      have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hw i) (hf i)).mp (hF ▸ h0.symm) i
        (mem_univ i)
      rcases mul_eq_zero.mp h2 with h3 | h3
      · rw [h3,zero_mul]
      · rw [hz h3,mul_zero]
    simp only [h1,sum_const_zero,ne_eq,Nat.add_one_ne_zero,not_false_eq_true,zero_pow]
    exact mul_nonneg (pow_nonneg hF0 _) hU
  · have h1 := Real.pow_arith_mean_le_arith_mean_pow univ (fun i => w i*f i/F) (fun i => v i/f i)
      (fun i _ => div_nonneg (mul_nonneg (hw i) (hf i)) hF0) (by rw [← sum_div]; exact div_self h0.ne')
      (fun i _ => div_nonneg (hv i) (hf i)) (n+1)
    have e1 : ∑ i, w i*f i/F*(v i/f i) = (∑ i, w i*v i)/F := by
      rw [sum_div]
      refine sum_congr rfl fun i _ => ?_
      by_cases h3 : f i = 0
      · rw [hz h3,h3]; simp
      · field_simp
    have e2 : ∑ i, w i*f i/F*(v i/f i)^(n+1) ≤ (∑ i, w i*u i)/F := by
      rw [sum_div]
      refine sum_le_sum fun i _ => ?_
      by_cases h3 : f i = 0
      · rw [h3]
        simp only [mul_zero,zero_div,zero_mul]
        exact div_nonneg (mul_nonneg (hw i) (hu i)) hF0
      · have h4 : 0 < f i := lt_of_le_of_ne (hf i) (Ne.symm h3)
        have h5 : (v i/f i)^(n+1) ≤ u i/f i := by
          rw [div_pow,div_le_div_iff₀ (pow_pos h4 _) h4]
          calc _ ≤ f i^n*u i*f i := mul_le_mul_of_nonneg_right (h i) h4.le
            _ = _ := by ring
        calc _ ≤ w i*f i/F*(u i/f i) := mul_le_mul_of_nonneg_left h5
              (div_nonneg (mul_nonneg (hw i) (hf i)) hF0)
          _ = _ := by field_simp
    rw [e1,div_pow] at h1
    have h2 := h1.trans e2
    rw [div_le_div_iff₀ (pow_pos h0 _) h0] at h2
    refine le_of_mul_le_mul_right ?_ h0
    calc _ ≤ _ := h2
      _ = _ := by ring

theorem blend_power (e : Cand k L o ≃ Fin m) {V F M : Finset (Fin L) → ℝ} {Z : ℝ} {n : ℕ}
    (hV : ∀ N, 0 ≤ V N) (hF : ∀ N, 0 ≤ F N) (hM : ∀ N, 0 ≤ M N) (hZ : 0 ≤ Z)
    (h : ∀ N, N.card ≤ d → V N^(n+1) ≤ F N^n*(Z*M N)) {E : Entries (Fin m)} (hE : E.card ≤ d) :
    blend (k:=k) e b (flatRow b V) E^(n+1) ≤
      blend (k:=k) e b (flatRow b F) E^n*(Z*blend (k:=k) e b (flatRow b M) E) := by
  classical
  unfold blend
  have h1 := average_power (n:=n) (w:=fun _ : Voter k => 1/(Fintype.card (Voter k):ℝ))
    (v:=fun g => if Fixed e b g E then flatRow b V (pull e b g E) else 0)
    (f:=fun g => if Fixed e b g E then flatRow b F (pull e b g E) else 0)
    (u:=fun g => Z*if Fixed e b g E then flatRow b M (pull e b g E) else 0)
    (fun _ => by positivity) (fun g => ?_) (fun g => ?_) (fun g => ?_) fun g => ?_
  · refine h1.trans (le_of_eq ?_)
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun g _ => mul_left_comm _ _ _
  · split
    · exact flatRow_nonneg hV _
    · exact le_rfl
  · split
    · exact flatRow_nonneg hF _
    · exact le_rfl
  · refine mul_nonneg hZ ?_
    split
    · exact flatRow_nonneg hM _
    · exact le_rfl
  · split
    · exact flat_power h ((pull_card (b:=b) e g E).trans hE)
    · simp

/-- Two names at one place have no weight. -/
theorem blend_double (e : Cand k L o ≃ Fin m) (w : Finset (Fin L) → ℝ) {E : Entries (Fin m)}
    (hE : ¬ Set.InjOn Prod.fst (E : Set (Fin m × Fin m))) : blend (k:=k) e b (flatRow b w) E = 0 := by
  classical
  unfold blend
  refine sum_eq_zero fun g _ => ?_
  split
  swap
  · exact mul_zero _
  rename_i hfix
  refine mul_eq_zero_of_right _ ?_
  unfold flatRow
  refine if_neg fun ⟨h1,h2⟩ => hE fun u hu v hv huv => ?_
  rcases hfix u hu with ⟨i,c,hi⟩ | ⟨hi,hu'⟩
  · rcases hfix v hv with ⟨j,d,hj⟩ | ⟨hj,_⟩
    · have hij : i = j := by
        rw [hi,hj] at huv; exact slot_inj e g huv
      subst hij
      have hpu : (i,c) ∈ pull e b g E := mem_filter.mpr ⟨mem_univ _,by rw [← hi]; exact hu⟩
      have hpv : (i,d) ∈ pull e b g E := mem_filter.mpr ⟨mem_univ _,by rw [← hj]; exact hv⟩
      have hcd : (i,c) = (i,d) := by
        by_cases hib : i.val < b
        · exact h1.1 (mem_coe.mpr (mem_filter.mpr ⟨hpu,hib⟩)) (mem_coe.mpr (mem_filter.mpr ⟨hpv,hib⟩)) rfl
        · exact h2.1 (mem_coe.mpr (mem_filter.mpr ⟨hpu,hib⟩)) (mem_coe.mpr (mem_filter.mpr ⟨hpv,hib⟩)) rfl
      rw [hi,hj,(Prod.mk.inj hcd).2]
    · exact absurd (by rw [← huv,hi]) (hj i)
  · rcases hfix v hv with ⟨j,d,hj⟩ | ⟨_,hv'⟩
    · exact absurd (by rw [huv,hj]) (hi j)
    · exact Prod.ext huv (by rw [← hu',← hv',huv])

variable (R : Room r L o b k P α A) {x : Fin r → ℝ} {y ε : ℝ}
include R

theorem favored_flag (hbd : 1 ≤ b) (hA : 2 ≤ A.card) (hs : A.card*α 0 0 ≤ P 1 0)
    (θ : Rival k A) {c : Fin L} (hc : c ∈ A) :
    weightOf b P α A θ {c} ≤ (1+1)/A.card := by
  have hK : (0:ℝ) < A.card := Nat.cast_pos.mpr (by omega)
  have h1 : (1:ℝ)/A.card ≤ (1+1)/A.card := div_le_div_of_nonneg_right (by norm_num) hK.le
  rcases θ with a | a
  · exact (single_flag R hbd hc).trans h1
  · have hP : P 1 0 ≤ 1 := by
      have h4 := R.flags.split 0 0 R.block
      have h5 := R.flags.zero 1 hbd
      rw [R.flags.one] at h4
      linarith
    have hα := R.flags.apos 0 0 (by omega)
    have h2 : ({c} : Finset (Fin L)) ∩ Aᶜ = ∅ := by simp [hc]
    change favorW b P α A a.1 {c} ≤ _
    unfold favorW
    rw [h2,card_singleton,card_empty,if_pos hbd]
    by_cases hca : a.1 = c
    · have h3 : ({c} : Finset (Fin L)) ∩ A.erase a.1 = ∅ := by rw [hca]; simp
      rw [h3,if_pos (by rw [hca]; exact mem_singleton_self _)]
      have h4 : falling (A.erase a.1).card (∅ : Finset (Fin L)).card * falling Aᶜ.card 0 = 1 := by
        simp [falling]
      rw [h4,div_one,card_empty,le_div_iff₀ hK]
      linarith
    · have h3 : ({c} : Finset (Fin L)) ∩ A.erase a.1 = {c} := by
        simp [hc,Ne.symm hca]
      rw [h3,if_neg (by simpa using hca)]
      have h4 : falling (A.erase a.1).card ({c} : Finset (Fin L)).card * falling Aᶜ.card 0 =
          (A.card:ℝ)-1 := by
        rw [card_singleton,card_erase_of_mem a.2]
        simp [falling,Nat.cast_sub (show 1 ≤ A.card by omega)]
      rw [h4,card_singleton,Nat.sub_self]
      have h5 : (2:ℝ) ≤ A.card := by exact_mod_cast hA
      rw [div_le_div_iff₀ (by linarith) hK]
      push_cast
      nlinarith

theorem share_le_one (j : ℕ) (v : Voter k × Perm (Fin L)) (c : Cand k L o) : share b j v c ≤ 1 := by
  have hb := R.block
  unfold share
  split
  · have h1 : (1:ℝ) ≤ size r b o j := by
      unfold size
      split
      · push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
      · exact_mod_cast (by omega : 1 ≤ r+b+o)
    exact (div_le_one (by linarith)).mpr h1
  · exact zero_le_one

/-- One guarantee for each rival, when rare records are left out. -/
theorem rare_bound (e : Cand k L o ≃ Fin m) {F₀ : Entries (Fin m) → ℝ} (hF₀ : Falls d F₀)
    {lam a : ℝ} {n : ℕ} (hl : 0 ≤ lam) (hε : 0 < ε) (ha : 0 ≤ a)
    {V M : Rival k A → Entries (Fin m) → ℝ} (hV : ∀ θ, Falls d (V θ)) (hM : ∀ θ, Falls d (M θ))
    (hcov : ∀ (θ : Rival k A) (E : Entries (Fin m)), Consistent E → E.card ≤ d →
      blend e b (chance (order b P α A θ)) E ≤ lam * V θ E)
    (hpow : ∀ (θ : Rival k A) (E : Entries (Fin m)), (places E).card ≤ d →
      V θ E^(n+1) ≤ F₀ E^n*(a*M θ E))
    (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) {W : ℝ}
    (hW : ∀ c : Cand k L o, ∑ θ : Rival k A, price x y θ *
      mean k (order b P α A θ) (fun v => share b (bar b A θ v) v c) ≤ W)
    {F : ℝ} (hF : F ∈ factors T m (perDraw d)) :
    ∑ θ : Rival k A, price x y θ *
      mean k (order b P α A θ) (fun v => share b (bar b A θ v) v (own o θ)) ≤
        F * (lam^T * ((1+ε)*W+((1+ε)^n)⁻¹*a^T*total k A x y)) := by
  classical
  have hk := R.groups
  have ho := R.out
  have hz (θ : Rival k A) : 0 ≤ price x y θ := by
    rcases θ with a | a
    · exact hx _
    · exact hy
  have hs (θ : Rival k A) (v) : 0 ≤ spread k (order b P α A θ) v := spread_nonneg (order_nonneg R θ) v
  have hs1 (θ : Rival k A) : ∑ v, spread k (order b P α A θ) v = 1 := by
    have := mean_pool (ρ:=order b P α A θ) hk fun _ => 1
    simp only [mean,mul_one,order_total R] at this
    exact this
  have hcov' (θ : Rival k A) (E : Entries (Fin m)) (hE : (places E).card ≤ d) :
      hit (spread k (order b P α A θ)) (shown e b) E ≤ lam * V θ E := by
    by_cases hc : Consistent E
    · unfold hit
      rw [hit_blend]
      exact hcov θ E hc (by rw [← hc.places_card]; exact hE)
    · refine (le_of_eq ?_).trans (mul_nonneg hl ((hV θ).nonneg E))
      unfold hit
      exact sum_eq_zero fun v _ => by rw [if_neg fun h => hc (matches_consistent h),mul_zero]
  have hprice : ∑ θ : Rival k A, price x y θ = total k A x y := by
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]
    unfold total
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      change ∑ _a : Fin (k i), x i = _
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    · change ∑ _a : {a // a ∈ A}, y = _
      rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
  have hmain := real_guarantee (w:=fun θ : Rival k A => spread k (order b P α A θ)) hs hs1 hF
    (B:=shown e b) (u:=fun θ v c => share b (bar b A θ v) v (e.symm c))
    (fun θ v => share_agrees e R.pool ho (bar_le θ v) v) (fun θ => e (own o θ)) hz
    (U:=lam^T * ((1+ε)*W+((1+ε)^n)⁻¹*a^T*total k A x y)) fun ρ => ?_
  · simp only [Equiv.symm_apply_apply] at hmain
    exact hmain
  · obtain ⟨q,hq0,hq1,hq⟩ := rare_lottery (T:=T) hF₀ (shown e b) ρ
    choose t ht0 ht1 ht using fun θ : Rival k A => hq _ (hs θ) (V θ) (M θ) (hV θ) (hM θ) lam ε a n
      hl hε ha (hcov' θ) (hpow θ)
    have hlT : 0 ≤ lam^T := pow_nonneg hl T
    set C := ((1+ε)^n)⁻¹*a^T with hC
    have hC0 : 0 ≤ C := by positivity
    let g (θ : Rival k A) (c : Fin m) : ℝ :=
      ∑ v, spread k (order b P α A θ) v * share b (bar b A θ v) v (e.symm c)
    have hg0 (θ : Rival k A) (c : Fin m) : 0 ≤ g θ c :=
      sum_nonneg fun v _ => mul_nonneg (hs θ v) (share_nonneg _ _ _)
    have hg1 (θ : Rival k A) (c : Fin m) : g θ c ≤ 1 := by
      rw [← hs1 θ]
      exact sum_le_sum fun v _ => mul_le_of_le_one_right (hs θ v) (share_le_one R _ _ _)
    have hW0 : 0 ≤ W := by
      refine le_trans ?_ (hW (.inr (.inr ⟨0,ho⟩)))
      exact sum_nonneg fun θ _ => mul_nonneg (hz θ)
        (sum_nonneg fun v _ => mul_nonneg (hs θ v) (share_nonneg _ _ _))
    have h1 : ∑ θ : Rival k A, price x y θ*∑ c, q c*g θ c ≤ W := by
      calc _ = ∑ c, q c*∑ θ : Rival k A, price x y θ*g θ c := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun c _ => sum_congr rfl fun θ _ => by ring
        _ ≤ ∑ c, q c*W := sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hW (e.symm c)) (hq0 c)
        _ ≤ W := by rw [← sum_mul]; exact mul_le_of_le_one_left hW0 hq1
    have h2 : ∑ θ : Rival k A, price x y θ*∑ c, t θ c*g θ c ≤ total k A x y := by
      rw [← hprice]
      refine sum_le_sum fun θ _ => mul_le_of_le_one_right (hz θ) ?_
      exact (sum_le_sum fun c _ => mul_le_of_le_one_right (ht0 θ c) (hg1 θ c)).trans (ht1 θ)
    calc _ ≤ ∑ θ : Rival k A, price x y θ * ∑ c, lam^T*((1+ε)*q c+C*t θ c)*g θ c :=
          sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_right (ht θ c) (hg0 θ c)) (hz θ)
      _ = lam^T*((1+ε)*(∑ θ : Rival k A, price x y θ*∑ c, q c*g θ c)+
          C*∑ θ : Rival k A, price x y θ*∑ c, t θ c*g θ c) := by
          rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum]
          refine sum_congr rfl fun θ _ => ?_
          rw [mul_sum,mul_sum,mul_sum,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
          exact sum_congr rfl fun c _ => by ring
      _ ≤ _ := by gcongr

/-- Elections whose likelihood ratio has a small second moment on every ballot. -/
theorem hide_rare (e : Cand k L o ≃ Fin m) (hd1 : 1 ≤ d) (hdb : d ≤ b) {n : ℕ} {D : ℝ}
    (hε : 0 < ε) (hM : Modest d A.card ((n:ℝ)+1) D P α)
    (hL : b+d < L) (hdL : (d:ℝ)*(b/((L:ℝ)-d)) < 1)
    (hx : ∀ i, 0 ≤ x i) (hy : 0 ≤ y) {W : ℝ} (hW0 : 0 < W)
    (hW : Cap r L o b k A x y (α 0 (b-1)) ((1+1)/A.card) W) (T : ℕ)
    (hr : (m:ℝ)*(((1+ε)^n)⁻¹*(1+growth d A.card ((n:ℝ)+1) D P α)^T) ≤ ε) :
    (gain x + y*A.card*solo r b (α 0 (b-1)))/
      ((1-(d:ℝ)*(b/((L:ℝ)-d)))⁻¹^T*((1+2*ε)*W)) ≤ drawCost m T d := by
  classical
  have ho := R.out
  have hm : 0 < m := Fin.pos (e (.inr (.inr ⟨0,ho⟩)))
  have hd0 : 0 < d := hd1
  have hg := growth_nonneg hM hd0
  set Z := 1+growth d A.card ((n:ℝ)+1) D P α with hZd
  have hZ : 1 ≤ Z := by linarith
  have hdK : d < A.card := by
    have h1 := hM.room
    have h2 : (d:ℝ) < A.card := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    exact_mod_cast h2
  set κ := (1-(d:ℝ)*(b/((L:ℝ)-d)))⁻¹
  have hκ : 0 < κ := inv_pos.mpr (by linarith)
  have hS (θ : Rival k A) := weight_steady R θ
  have hSF : Steady b (flagW b P A) := ⟨flag_nonneg R.flags A,fun N hN =>
    (flag_step R.flags R.hidden.le R.fillers hN).le⟩
  have hfl := moment_flags R.flags hdb hd0 hM
  let Q : Rival k A → Finset (Fin L) → ℝ := fun θ => match θ with
    | .inl _ => flagW b P A
    | .inr a => favorW d (fun j k => momentP d A.card ((n:ℝ)+1) D P α j k/Z)
        (fun j k => momentA A.card ((n:ℝ)+1) D P α j k/Z) A a.1
  have hSQ (θ : Rival k A) : Steady b (Q θ) := by
    rcases θ with a | a
    · exact hSF
    · exact short_steady hfl a.2 hdK (hdb.trans R.fillers)
  have hQ1 (θ : Rival k A) : Q θ ∅ ≤ 1 := by
    rcases θ with a | a
    · exact (flag_empty R.flags A).le
    · exact (favor_empty hfl A a.1).le
  have hw1 (θ : Rival k A) : weightOf b P α A θ ∅ ≤ 1 := by
    rcases θ with a | a
    · exact (flag_empty R.flags A).le
    · exact (favor_empty R.flags A a.1).le
  have hpow (θ : Rival k A) (N : Finset (Fin L)) (hN : N.card ≤ d) :
      weightOf b P α A θ N^(n+1) ≤ flagW b P A N^n*(Z*Q θ N) := by
    rcases θ with a | a
    · change flagW b P A N^(n+1) ≤ flagW b P A N^n*(Z*flagW b P A N)
      have := flag_nonneg R.flags A N
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left this hZ) (pow_nonneg this n)
    · exact favor_power R.flags a.2 hdb hd0 hM R.fillers hN
  refine cost_of_factors hm (by positivity) fun F hF => ?_
  have hF0 : 0 ≤ F := by linarith [hF.1]
  have htot : total k A x y ≤ m*W := by
    have h1 : r+b+o ≤ m := by
      have h2 : Fintype.card (Cand k L o) = m := by
        rw [Fintype.card_congr e,Fintype.card_fin]
      rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_sigma] at h2
      simp only [Fintype.card_fin] at h2
      have h3 : ∑ _i : Fin r, 1 ≤ ∑ i, k i := sum_le_sum fun i _ => R.groups i
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h3
      have := R.pool
      omega
    have h2 : (0:ℝ) < ((r+b+o:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have h3 : 0 ≤ y*A.card*(α 0 (b-1)*b/Aᶜ.card) := by
      have := R.flags.apos 0 (b-1) (by have := R.block; omega)
      positivity
    have h4 : total k A x y/((r+b+o:ℕ):ℝ) ≤ W := by linarith [hW.plain]
    rw [div_le_iff₀ h2] at h4
    refine h4.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) hW0.le
  refine (own_total R hx hy).trans ?_
  refine (rare_bound (T:=T) (d:=d) (n:=n) R e (flat_falls e R.groups R.pool hSF (flag_empty R.flags A).le)
    hκ.le hε (by linarith : 0 ≤ Z) (V:=fun θ => blend e b (flatRow b (weightOf b P α A θ)))
    (M:=fun θ => blend e b (flatRow b (Q θ)))
    (fun θ => flat_falls e R.groups R.pool (hS θ) (hw1 θ))
    (fun θ => flat_falls e R.groups R.pool (hSQ θ) (hQ1 θ))
    (fun θ E hE hc => ?_) (fun θ E hE => ?_)
    hx hy (column_max R hx hy (fun θ c hc => ?_) hW) hF).trans ?_
  · refine blend_le e (fun E' hE' hc' => ?_) hE hc
    have h3 := weight_flat (T:=1) R.pool (N:=d) hL hdL (fun _ => hS θ)
      (S:=fun _ => E') (.inl (by simpa using hc'))
    simp only [flatWeight,univ_unique,prod_singleton] at h3
    exact h3
  · by_cases hi : Set.InjOn Prod.fst (E : Set (Fin m × Fin m))
    · refine blend_power e (hS θ).nonneg (flag_nonneg R.flags A) (hSQ θ).nonneg (by linarith)
        (hpow θ) ?_
      rw [← card_image_of_injOn hi]; exact hE
    · rw [blend_double e _ hi,blend_double e _ hi,blend_double e _ hi]
      simp only [mul_zero,ne_eq,Nat.add_one_ne_zero,not_false_eq_true,zero_pow,le_refl]
  · exact favored_flag R R.block (by omega) (hM.sign 0 0 (by omega)) θ hc
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hκ.le T)) hF0
    have h1 : ((1+ε)^n)⁻¹*Z^T*total k A x y ≤ ε*W := by
      calc _ ≤ ((1+ε)^n)⁻¹*Z^T*(m*W) := mul_le_mul_of_nonneg_left htot (by positivity)
        _ = (m:ℝ)*(((1+ε)^n)⁻¹*Z^T)*W := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr hW0.le
    linarith

#print axioms JointRanks.Hide.hide_rare
end JointRanks.Hide
