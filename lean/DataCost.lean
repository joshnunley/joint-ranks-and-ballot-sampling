import RealLaw
import RationalNear

/-! Rules that see exact counts. The data are the electorate totals of a family of statistics
of one ballot. Tables of order d, with or without head-to-head totals, are examples. -/
noncomputable section
namespace JointRanks.Reading
open Finset Filter Topology
variable {m T : ℕ}

/-- The two electorates have the same totals for every statistic in K. -/
def Agree (K : Set (Ballot m → ℤ)) {n : ℕ} (P Q : Fin n → Ballot m) : Prop :=
  ∀ κ ∈ K, ∑ v, κ (P v) = ∑ v, κ (Q v)

/-- Factors that some rule attains when it sees the data and the number of voters. -/
def dataFactors (K : Set (Ballot m → ℤ)) : Set ℝ :=
  {F | 0 ≤ F ∧ ∀ n : ℕ, 0 < n → ∃ q : (Fin n → Ballot m) → Fin m → ℝ, (∀ P, lottery (q P)) ∧
    (∀ P Q, Agree K P Q → q P = q Q) ∧
    ∀ P : Fin n → Ballot m, ∀ u : Fin n → Fin m → ℝ, (∀ i, agrees (P i) (u i)) →
      ∀ a, welfare u a ≤ F * ∑ c, q P c * welfare u c}

def dataCost (K : Set (Ballot m → ℤ)) : ℝ := sInf (dataFactors K)

/-- Counts of the ballots on which d given candidates have given positions. -/
def tableStats (m d : ℕ) : Set (Ballot m → ℤ) :=
  {κ | ∃ (S : Finset (Fin m)) (u : Fin m → Fin m), S.card = d ∧
    κ = fun G => if ∀ c ∈ S, G.symm c = u c then 1 else 0}

/-- Head-to-head totals. -/
def pairStats (m : ℕ) : Set (Ballot m → ℤ) :=
  {κ | ∃ a b : Fin m, κ = fun G => if G.symm a < G.symm b then 1 else 0}

/-- The number D_{m,d}: the best guarantee from the tables of order d. -/
def tableCost (m d : ℕ) : ℝ := dataCost (tableStats m d)

/-- The best guarantee when all head-to-head totals are supplied too. -/
def pairCost (m d : ℕ) : ℝ := dataCost (tableStats m d ∪ pairStats m)

variable {K K' : Set (Ballot m → ℤ)}

theorem lottery_uniform (hm : 0 < m) : lottery fun _ : Fin m => (1:ℝ)/m := by
  have : (0:ℝ) < m := Nat.cast_pos.mpr hm
  exact ⟨fun _ => by positivity,by simp [this.ne']⟩

theorem data_nonempty (hm : 0 < m) (K : Set (Ballot m → ℤ)) : (m:ℝ) ∈ dataFactors K := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨hp.le,fun n hn => ⟨fun _ _ => 1/m,fun _ => lottery_uniform hm,fun _ _ _ => rfl,
    fun P u hu a => ?_⟩⟩
  rw [← mul_sum,welfare_total hn hu,mul_one,mul_one_div_cancel hp.ne',← welfare_total hn hu]
  exact single_le_sum (fun c _ => welfare_nonneg hu c) (mem_univ a)

theorem data_below (K : Set (Ballot m → ℤ)) : BddBelow (dataFactors K) := ⟨0,fun _ h => h.1⟩

/-- More data give no larger cost. -/
theorem data_mono (hm : 0 < m) (h : ∀ {n : ℕ} (P Q : Fin n → Ballot m), Agree K' P Q → Agree K P Q) :
    dataCost K' ≤ dataCost K := by
  refine csInf_le_csInf (data_below _) ⟨_,data_nonempty hm K⟩ fun F hF => ⟨hF.1,fun n hn => ?_⟩
  obtain ⟨q,h1,h2,h3⟩ := hF.2 n hn
  exact ⟨q,h1,fun P Q hPQ => h2 P Q (h P Q hPQ),h3⟩

theorem data_nonneg (K : Set (Ballot m → ℤ)) : 0 ≤ dataCost K := Real.sInf_nonneg fun _ h => h.1

/-- Factors attained on each electorate by a lottery that may depend on all rankings. -/
def fullFactors (m : ℕ) : Set ℝ :=
  {F | 0 ≤ F ∧ ∀ n : ℕ, 0 < n → ∀ P : Fin n → Ballot m, ∃ q : Fin m → ℝ, lottery q ∧
    ∀ u : Fin n → Fin m → ℝ, (∀ i, agrees (P i) (u i)) →
      ∀ a, welfare u a ≤ F * ∑ c, q c * welfare u c}

theorem data_full (K : Set (Ballot m → ℤ)) : dataFactors K ⊆ fullFactors m := fun F hF =>
  ⟨hF.1,fun n hn P => by
    obtain ⟨q,h1,_,h3⟩ := hF.2 n hn
    exact ⟨q P,h1 P,h3 P⟩⟩

variable {limit : Asked T m → Prop}

theorem emitted_lottery {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (h0 : ∀ ω, 0 ≤ w ω) (h1 : ∑ ω, w ω = 1)
    (ρ : Rule T m limit) (B : Ω → Ballot m) : lottery (emitted w ρ B) := by
  refine ⟨fun c => sampled_nonneg h0 fun _ => (ρ.output_lottery _).1 _,?_⟩
  unfold emitted
  rw [← sampled_sum]
  simp only [(ρ.output_lottery _).2]
  exact sampled_const h1 1

theorem earned_emitted {n : ℕ} (ρ : Rule T m limit) (P : Fin n → Ballot m) (u : Fin n → Fin m → ℝ) :
    earned ρ P u = ∑ c, emitted (fun _ => (1:ℝ)/n) ρ P c * welfare u c := by
  unfold earned emitted
  rw [sampled_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_comm,← sampled_mul]
  exact congrArg _ (funext fun y => mul_comm _ _)

theorem draws_full : factors T m limit ⊆ fullFactors m := fun F hF =>
  ⟨hF.1,fun n hn P => by
    obtain ⟨ρ,hρ⟩ := hF.2 n hn
    refine ⟨emitted (fun _ => (1:ℝ)/n) ρ P,emitted_lottery (fun _ => by positivity)
      (uniform_total hn) ρ P,fun u hu a => ?_⟩
    rw [← earned_emitted]
    exact hρ P u hu a⟩

/-- Averaged guarantee for real laws with the same data. -/
theorem data_guarantee {Ω Θ : Type} [Fintype Ω] [Fintype Θ] [DecidableEq Ω] {w : Θ → Ω → ℝ}
    (h0 : ∀ θ ω, 0 ≤ w θ ω) (h1 : ∀ θ, ∑ ω, w θ ω = 1) {B : Ω → Ballot m}
    (hK : ∀ κ ∈ K, ∀ θ θ', ∑ ω, w θ ω*κ (B ω) = ∑ ω, w θ' ω*κ (B ω))
    {F : ℝ} (hF : F ∈ dataFactors K) {u : Θ → Ω → Fin m → ℝ}
    (hu : ∀ θ ω, agrees (B ω) (u θ ω)) (a : Θ → Fin m) {z : Θ → ℝ} (hz : ∀ θ, 0 ≤ z θ) {U : ℝ}
    (hU : ∀ q : Fin m → ℝ, lottery q → ∑ θ, z θ * ∑ c, q c * ∑ ω, w θ ω * u θ ω c ≤ U) :
    ∑ θ, z θ * ∑ ω, w θ ω * u θ ω (a θ) ≤ F * U := by
  classical
  rcases isEmpty_or_nonempty Θ with hΘ | ⟨⟨θ₀⟩⟩
  · have hm : 0 < m ∨ m = 0 := by omega
    simp only [univ_eq_empty,sum_empty] at hU ⊢
    obtain ⟨q,h,_,_⟩ := hF.2 1 one_pos
    by_cases hB : Nonempty (Ballot m)
    · exact mul_nonneg hF.1 (hU _ (h fun _ => hB.some))
    · exact absurd ⟨Equiv.refl _⟩ hB
  obtain ⟨y,hy0,hy,hyc⟩ := rational_near (fun e : Θ × Ω => w e.1 e.2) fun e => h0 _ _
  have hsum (κ : Ω → ℤ) (h : ∀ θ θ', ∑ ω, w θ ω*κ ω = ∑ ω, w θ' ω*κ ω) (N θ θ') :
      ∑ ω, y N (θ,ω)*κ ω = ∑ ω, y N (θ',ω)*κ ω := by
    have h2 (f : Θ × Ω → ℝ) : ∑ e : Θ × Ω, (((if e.1 = θ then (κ e.2:ℚ) else 0)-
        if e.1 = θ' then (κ e.2:ℚ) else 0 : ℚ):ℝ)*f e =
        ∑ ω, f (θ,ω)*κ ω-∑ ω, f (θ',ω)*κ ω := by
      rw [Fintype.sum_prod_type]
      have h3 (t : Θ) : ∑ e : Θ, ∑ ω, (if e = t then (κ ω:ℝ) else 0)*f (e,ω) = ∑ ω, f (t,ω)*κ ω := by
        rw [sum_eq_single t]
        · exact sum_congr rfl fun ω _ => by rw [if_pos rfl,mul_comm]
        · intro e _ he
          exact sum_eq_zero fun ω _ => by rw [if_neg he,zero_mul]
        · simp
      rw [← h3 θ,← h3 θ',← sum_sub_distrib]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun ω _ => ?_
      push_cast
      rw [sub_mul]
      congr 1 <;> split <;> simp
    have h4 := hyc N _ ((h2 _).trans (sub_eq_zero.mpr (h θ θ')))
    have h5 := h2 fun e => (y N e:ℝ)
    have h6 : (∑ ω, (y N (θ,ω):ℝ)*κ ω)-∑ ω, (y N (θ',ω):ℝ)*κ ω = 0 := by
      rw [← h5]; exact_mod_cast h4
    have h7 := sub_eq_zero.mp h6
    exact_mod_cast h7
  let s (N : ℕ) : ℝ := ∑ ω, (y N (θ₀,ω):ℝ)
  have hs (N θ) : ∑ ω, (y N (θ,ω):ℝ) = s N := by
    have := hsum (fun _ => 1) (fun θ θ' => by simp [h1]) N θ θ₀
    simp only [Int.cast_one,mul_one] at this
    change ∑ ω, (y N (θ,ω):ℝ) = ∑ ω, (y N (θ₀,ω):ℝ)
    exact_mod_cast this
  have hs1 : Tendsto s atTop (𝓝 1) := by
    rw [← h1 θ₀]
    exact tendsto_finsetSum _ fun ω _ => hy (θ₀,ω)
  let v (N : ℕ) (θ : Θ) (ω : Ω) : ℝ := y N (θ,ω)/s N
  have hv (θ ω) : Tendsto (fun N => v N θ ω) atTop (𝓝 (w θ ω)) := by
    have := (hy (θ,ω)).div hs1 one_ne_zero
    rw [div_one] at this
    exact this
  let g (N : ℕ) (θ : Θ) (c : Fin m) : ℝ := ∑ ω, v N θ ω * u θ ω c
  let g' (θ : Θ) (c : Fin m) : ℝ := ∑ ω, w θ ω * u θ ω c
  have hg (θ c) : Tendsto (fun N => g N θ c) atTop (𝓝 (g' θ c)) :=
    tendsto_finsetSum _ fun ω _ => (hv θ ω).mul_const _
  let r (N : ℕ) : ℝ := ∑ θ, z θ * ∑ c, |g N θ c - g' θ c|
  have hr : Tendsto r atTop (𝓝 0) := by
    have h2 : Tendsto r atTop (𝓝 (∑ θ, z θ * ∑ c, |g' θ c - g' θ c|)) :=
      tendsto_finsetSum _ fun θ _ => (tendsto_finsetSum _ fun c _ =>
        ((hg θ c).sub_const _).abs).const_mul _
    simpa using h2
  have hstep : ∀ᶠ N in atTop, ∑ θ, z θ * g N θ (a θ) ≤ F * (U + r N) := by
    filter_upwards [hs1.eventually_const_lt one_pos] with N hN
    obtain ⟨n,hn,hφ⟩ := realize (w:=v N) (fun θ ω => div_nonneg (Rat.cast_nonneg.mpr (hy0 _ _)) hN.le)
      (fun θ => by simp only [v]; rw [← sum_div,hs,div_self hN.ne'])
      (fun θ ω => ⟨y N (θ,ω)/∑ ω, y N (θ₀,ω),by push_cast; rfl⟩)
    choose φ hφ using hφ
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    obtain ⟨q,hq1,hq2,hq3⟩ := hF.2 n hn
    have hsame (θ) : q (fun i => B (φ θ i)) = q (fun i => B (φ θ₀ i)) := by
      refine hq2 _ _ fun κ hκ => ?_
      have h2 (t : Θ) : ((∑ i, κ (B (φ t i)):ℤ):ℝ) = n*∑ ω, v N t ω*κ (B ω) := by
        rw [← (hφ t).mean fun ω => (κ (B ω):ℝ),← mul_sum,← mul_assoc,
          mul_one_div_cancel hn'.ne',one_mul]
        push_cast; rfl
      have h3 : ∑ ω, v N θ ω*κ (B ω) = ∑ ω, v N θ₀ ω*κ (B ω) := by
        have h4 := hsum (fun ω => κ (B ω)) (hK κ hκ) N θ θ₀
        have h5 : ∑ ω, (y N (θ,ω):ℝ)*κ (B ω) = ∑ ω, (y N (θ₀,ω):ℝ)*κ (B ω) := by exact_mod_cast h4
        simp only [v,div_mul_eq_mul_div]
        rw [← sum_div,← sum_div,h5]
      have h6 : ((∑ i, κ (B (φ θ i)):ℤ):ℝ) = (∑ i, κ (B (φ θ₀ i)):ℤ) := by rw [h2,h2,h3]
      exact_mod_cast h6
    set Q := q (fun i => B (φ θ₀ i))
    have hQ : lottery Q := hq1 _
    have hwel (θ c) : welfare (fun i => u θ (φ θ i)) c = g N θ c := by
      change _ = ∑ ω, v N θ ω * u θ ω c
      rw [← (hφ θ).mean fun ω => u θ ω c,← mul_sum]
      unfold welfare
      ring
    calc _ ≤ ∑ θ, z θ * (F * ∑ c, Q c * g N θ c) := by
          refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hz θ)
          have h2 := hq3 (fun i => B (φ θ i)) (fun i => u θ (φ θ i)) (fun i => hu θ _) (a θ)
          rw [hsame θ] at h2
          simpa only [hwel] using h2
      _ = F * ∑ θ, z θ * ∑ c, Q c * g N θ c := by
          rw [mul_sum]; exact sum_congr rfl fun θ _ => by ring
      _ ≤ F * (U + r N) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (add_le_add_left (hU Q hQ) _)) hF.1
          simp only [r]
          rw [← sum_add_distrib]
          refine sum_le_sum fun θ _ => ?_
          rw [← mul_add,← sum_add_distrib]
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => ?_) (hz θ)
          have h4 : Q c ≤ 1 := by rw [← hQ.2]; exact single_le_sum (fun c _ => hQ.1 c) (mem_univ c)
          have h5 := le_abs_self (g N θ c - g' θ c)
          have h6 := abs_nonneg (g N θ c - g' θ c)
          change _ ≤ Q c * g' θ c + _
          have h7 : Q c*(g N θ c-g' θ c) ≤ 1*|g N θ c-g' θ c| :=
            (mul_le_mul_of_nonneg_left h5 (hQ.1 c)).trans (mul_le_mul_of_nonneg_right h4 h6)
          linarith
  have hl : Tendsto (fun N => ∑ θ, z θ * g N θ (a θ)) atTop (𝓝 (∑ θ, z θ * g' θ (a θ))) :=
    tendsto_finsetSum _ fun θ _ => (hg θ (a θ)).const_mul _
  have hR : Tendsto (fun N => F * (U + r N)) atTop (𝓝 (F * (U + 0))) :=
    (hr.const_add U).const_mul F
  rw [add_zero] at hR
  exact le_of_tendsto_of_tendsto hl hR hstep

#print axioms JointRanks.Reading.data_guarantee
#print axioms JointRanks.Reading.data_mono
end JointRanks.Reading
