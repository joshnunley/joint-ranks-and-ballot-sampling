import RankingLimit

/-! The finite lists behind the limit of the cost at a square-root electorate. Each of N
lists orders the same k names. A name costs z once, and position i of list v may use any
amount up to the cost of its name. Zero amounts at the end stand for a list that stops
early, so short lists and lists with other names are included. -/
noncomputable section
namespace JointRanks.Templates
open Finset Filter Topology JointRanks.Reading JointRanks.Rankings
variable {k N : ℕ} {μ ν : ℝ}

/-- Amounts s and costs z that respect the unit load of every name and the budget. -/
structure Fits (μ : ℝ) (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ) : Prop where
  low : ∀ v i, 0 ≤ s v i
  high : ∀ v i, s v i ≤ z (P v i)
  cost : ∀ a, 0 ≤ z a
  load : ∀ a, ∑ v, later (s v) ((P v).symm a) ≤ 1
  budget : ∑ a, z a ≤ μ*N

/-- The mean returns that are possible with budget μ. -/
def returns (μ : ℝ) : Set ℝ := {h | ∃ (k N : ℕ) (P : Fin N → Ballot k) (z : Fin k → ℝ)
  (s : Fin N → Fin k → ℝ), 0 < N ∧ Fits μ P z s ∧ h = (∑ v, gain (s v))/N}

/-- The function written 𝓗 in the paper. -/
def share (μ : ℝ) : ℝ := sSup (returns μ)

variable {P : Fin N → Ballot k} {z : Fin k → ℝ} {s : Fin N → Fin k → ℝ}

theorem gain_first (x : Fin k → ℝ) (hk : 0 < k) : gain x = later x ⟨0,hk⟩ := by
  unfold gain later
  exact sum_congr rfl fun j _ => by rw [if_pos (Fin.le_def.mpr (Nat.zero_le _))]

theorem gain_nonneg {x : Fin k → ℝ} (hx : ∀ i, 0 ≤ x i) : 0 ≤ gain x :=
  sum_nonneg fun i _ => div_nonneg (hx i) (by positivity)

theorem Fits.gain_one (h : Fits μ P z s) (v : Fin N) : gain (s v) ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp [gain]
  rw [gain_first _ hk]
  refine le_trans ?_ (h.load (P v ⟨0,hk⟩))
  refine le_trans (le_of_eq ?_) (single_le_sum (f:=fun w => later (s w) ((P w).symm (P v ⟨0,hk⟩)))
    (fun w _ => later_nonneg (h.low w) _) (mem_univ v))
  simp

theorem Fits.mean_one (h : Fits μ P z s) (hN : 0 < N) : (∑ v, gain (s v))/N ≤ 1 := by
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [div_le_one hN']
  calc _ ≤ ∑ _v : Fin N, (1:ℝ) := sum_le_sum fun v _ => h.gain_one v
    _ = N := by simp

theorem returns_bounded (μ : ℝ) : BddAbove (returns μ) := by
  refine ⟨1,?_⟩
  rintro _ ⟨k,N,P,z,s,hN,h,rfl⟩
  exact h.mean_one hN

theorem returns_zero (hμ : 0 ≤ μ) : 0 ∈ returns μ := by
  refine ⟨0,1,fun _ => Equiv.refl _,fun _ => 0,fun _ _ => 0,one_pos,
    ⟨fun _ _ => le_rfl,fun _ _ => le_rfl,fun _ => le_rfl,fun a => a.elim0,by simpa using hμ⟩,?_⟩
  simp [gain]

theorem share_nonneg (hμ : 0 ≤ μ) : 0 ≤ share μ := le_csSup (returns_bounded μ) (returns_zero hμ)

theorem share_one (hμ : 0 ≤ μ) : share μ ≤ 1 := by
  refine csSup_le ⟨_,returns_zero hμ⟩ ?_
  rintro _ ⟨k,N,P,z,s,hN,h,rfl⟩
  exact h.mean_one hN

theorem Fits.le_share (h : Fits μ P z s) (hN : 0 < N) : (∑ v, gain (s v))/N ≤ share μ :=
  le_csSup (returns_bounded μ) ⟨k,N,P,z,s,hN,h,rfl⟩

theorem Fits.mono (h : Fits μ P z s) (hμ : μ ≤ ν) : Fits ν P z s :=
  ⟨h.low,h.high,h.cost,h.load,h.budget.trans (mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg N))⟩

theorem share_mono (h0 : 0 ≤ μ) (hμ : μ ≤ ν) : share μ ≤ share ν := by
  refine csSup_le ⟨_,returns_zero h0⟩ ?_
  rintro _ ⟨k,N,P,z,s,hN,h,rfl⟩
  exact (h.mono hμ).le_share hN

theorem later_scale (c : ℝ) (x : Fin k → ℝ) (i : Fin k) :
    later (fun j => c*x j) i = c*later x i := by
  unfold later
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by split <;> ring

theorem gain_scale (c : ℝ) (x : Fin k → ℝ) : gain (fun j => c*x j) = c*gain x := by
  unfold gain
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem Fits.scale (h : Fits μ P z s) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    Fits (c*μ) P (fun a => c*z a) fun v i => c*s v i := by
  refine ⟨fun v i => mul_nonneg h0 (h.low v i),fun v i => mul_le_mul_of_nonneg_left (h.high v i) h0,
    fun a => mul_nonneg h0 (h.cost a),fun a => ?_,?_⟩
  · simp only [later_scale]
    rw [← mul_sum]
    exact mul_le_one₀ h1 (sum_nonneg fun v _ => later_nonneg (h.low v) _) (h.load a)
  · rw [← mul_sum,mul_assoc]
    exact mul_le_mul_of_nonneg_left h.budget h0

theorem share_scale (hμ : 0 ≤ μ) {c : ℝ} (h0 : 0 < c) (h1 : c ≤ 1) : c*share μ ≤ share (c*μ) := by
  rw [← le_div_iff₀' h0]
  refine csSup_le ⟨_,returns_zero hμ⟩ ?_
  rintro _ ⟨k,N,P,z,s,hN,h,rfl⟩
  rw [le_div_iff₀' h0]
  refine le_trans (le_of_eq ?_) ((h.scale h0.le h1).le_share hN)
  simp only [gain_scale]
  rw [← mul_sum,mul_div_assoc]

theorem share_change (h0 : 0 < μ) (hμ : μ ≤ ν) : share ν-share μ ≤ (ν-μ)/ν := by
  have hν := h0.trans_le hμ
  have h := share_scale hν.le (div_pos h0 hν) ((div_le_one hν).mpr hμ)
  rw [div_mul_cancel₀ _ hν.ne'] at h
  have h1 := share_one hν.le
  have h2 : (ν-μ)/ν = 1-μ/ν := by field_simp
  have h3 : 0 ≤ 1-μ/ν := by rw [sub_nonneg,div_le_one hν]; exact hμ
  rw [h2]
  nlinarith

theorem share_near (h0 : 0 < μ) (h1 : 0 < ν) : |share ν-share μ| ≤ |ν-μ|/μ := by
  rcases le_total μ ν with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (share_mono h0.le h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact (share_change h0 h).trans (div_le_div_of_nonneg_left (sub_nonneg.mpr h) h0 h)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (share_mono h1.le h)),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact share_change h1 h

theorem share_continuous (h0 : 0 < μ) : ContinuousAt share μ := by
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun ν => |ν-μ|/μ) (𝓝 μ) (𝓝 0) := by
    have : Tendsto (fun ν => |ν-μ|/μ) (𝓝 μ) (𝓝 (|μ-μ|/μ)) :=
      ((continuous_id.sub continuous_const).abs.div_const μ).tendsto μ
    simpa using this
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h
  filter_upwards [lt_mem_nhds h0] with ν hν
  rw [Real.dist_eq]
  exact share_near h0 hν

/-- Lists of length r over any finite set of names. -/
theorem lists_share {A : Type} [Fintype A] [DecidableEq A] {r : ℕ} (hN : 0 < N)
    (a : Fin N → Fin r ↪ A) (c : A → ℝ) (x : Fin N → Fin r → ℝ) (h1 : ∀ v i, 0 ≤ x v i)
    (h2 : ∀ v i, x v i ≤ c (a v i)) (h3 : ∀ b, 0 ≤ c b)
    (h4 : ∀ b, ∑ v, ∑ i, (if a v i = b then later (x v) i else 0) ≤ 1) (h5 : ∑ b, c b ≤ μ*N) :
    (∑ v, gain (x v))/N ≤ share μ := by
  classical
  set k := Fintype.card A with hk
  let e : A ≃ Fin k := Fintype.equivFin A
  have hr : r ≤ k := by simpa using Fintype.card_le_of_embedding (a ⟨0,hN⟩)
  let ι : Fin r → Fin k := Fin.castLE hr
  have hι : Function.Injective ι := Fin.castLE_injective hr
  have hP (v) : ∃ B : Ballot k, ∀ i, B (ι i) = e (a v i) := by
    let f : Fin k → Fin k := fun i => if h : i.val < r then e (a v ⟨i.val,h⟩) else i
    have hf (i : Fin r) : f (ι i) = e (a v i) := by
      have : (ι i).val < r := i.isLt
      simp only [f,dif_pos this]
      rfl
    obtain ⟨g,hg⟩ := Finset.exists_equiv_extend_of_card_eq (α:=Fin k) (β:=Fin k) (t:=univ) (by simp)
      (s:=univ.image ι) (f:=f) (subset_univ _) (by
        intro i hi j hj hij
        simp only [coe_image,coe_univ,Set.image_univ,Set.mem_range] at hi hj
        obtain ⟨i,rfl⟩ := hi
        obtain ⟨j,rfl⟩ := hj
        rw [hf,hf] at hij
        rw [(a v).injective (e.injective hij)])
    refine ⟨g.trans (Equiv.subtypeUnivEquiv mem_univ),fun i => ?_⟩
    rw [← hf]
    exact hg _ (mem_image_of_mem _ (mem_univ i))
  choose B hB using hP
  let s (v : Fin N) (i : Fin k) : ℝ := if h : i.val < r then x v ⟨i.val,h⟩ else 0
  have hs (v) (i : Fin r) : s v (ι i) = x v i := by
    have : (ι i).val < r := i.isLt
    simp only [s,dif_pos this]
    rfl
  have hs0 (v) (i : Fin k) (h : i ∉ Set.range ι) : s v i = 0 := by
    simp only [s]
    rw [dif_neg]
    exact fun h' => h ⟨⟨i.val,h'⟩,rfl⟩
  have hgain (v) : gain (s v) = gain (x v) := by
    unfold gain
    refine (Fintype.sum_of_injective ι hι _ _ (fun i hi => by rw [hs0 v i hi,zero_div])
      fun i => ?_).symm
    rw [hs]; rfl
  have hlater (v) (i : Fin r) : later (s v) (ι i) = later (x v) i := by
    unfold later
    refine (Fintype.sum_of_injective ι hι _ _ (fun j hj => by rw [hs0 v j hj]; simp)
      fun j => ?_).symm
    rw [hs]; rfl
  have hlater0 (v) (i : Fin k) (h : i ∉ Set.range ι) : later (s v) i = 0 := by
    unfold later
    refine sum_eq_zero fun j _ => ?_
    split
    · rename_i hij
      rw [hs0 v j,zero_div]
      rintro ⟨l,rfl⟩
      exact h ⟨⟨i.val,lt_of_le_of_lt (Fin.le_def.mp hij) l.isLt⟩,rfl⟩
    · rfl
  have hfit : Fits μ B (fun b => c (e.symm b)) s := by
    refine ⟨fun v i => ?_,fun v i => ?_,fun b => h3 _,fun b => ?_,?_⟩
    · by_cases h : i ∈ Set.range ι
      · obtain ⟨i,rfl⟩ := h; rw [hs]; exact h1 v i
      · rw [hs0 v i h]
    · by_cases h : i ∈ Set.range ι
      · obtain ⟨i,rfl⟩ := h; rw [hs,hB,e.symm_apply_apply]; exact h2 v i
      · rw [hs0 v i h]; exact h3 _
    · refine le_trans (sum_le_sum fun v _ => ?_) (h4 (e.symm b))
      by_cases h : (B v).symm b ∈ Set.range ι
      · obtain ⟨i,hi⟩ := h
        have h6 : a v i = e.symm b := by
          rw [Equiv.eq_symm_apply,← hB,hi,Equiv.apply_symm_apply]
        rw [← hi,hlater]
        refine le_trans (by rw [if_pos h6]) (single_le_sum
          (f:=fun i => if a v i = e.symm b then later (x v) i else 0) (fun j _ => ?_) (mem_univ i))
        split
        · exact later_nonneg (h1 v) _
        · exact le_rfl
      · rw [hlater0 v _ h]
        refine sum_nonneg fun j _ => ?_
        split
        · exact later_nonneg (h1 v) _
        · exact le_rfl
    · rw [Equiv.sum_comp e.symm c]; exact h5
  simpa only [hgain] using hfit.le_share hN

#print axioms JointRanks.Templates.share_continuous
#print axioms JointRanks.Templates.lists_share
end JointRanks.Templates
