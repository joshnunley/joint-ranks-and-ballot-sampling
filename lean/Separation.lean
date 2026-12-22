import Batches
import Rigidity

/-! One family of electorates with equal tables: every member is almost worst possible, one
lottery serves all electorates with these tables, and the set of the first d+1 names cannot
be predicted. -/
noncomputable section
namespace JointRanks.Predict
open Finset Real Filter Topology JointRanks.Reading JointRanks.Rankings JointRanks.Stationary
open JointRanks.Templates (soloFactors solo solo_below tail_gap optimal_sum gap_antitone x_antitone
  left_le_one gap_small)
variable {m n d q : ℕ}

/-- The sum of the letters. -/
def total (d q : ℕ) : (Fin (d+1) → ZMod q) →+ ZMod q where
  toFun z := ∑ i, z i
  map_zero' := by simp
  map_add' x y := by simp [sum_add_distrib]

theorem total_free (I : Finset (Fin (d+1))) (hI : I.card ≤ d) (δ : ZMod q) :
    ∃ e : Fin (d+1) → ZMod q, (∀ i ∈ I, e i = 0) ∧ total d q e = δ := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, j ∉ I := by
    by_contra hc
    push Not at hc
    have : I = univ := eq_univ_of_forall hc
    rw [this] at hI; simp at hI
  refine ⟨Pi.single j δ,fun i hi => ?_,?_⟩
  · rw [Pi.single_apply,if_neg]
    rintro rfl
    exact hj hi
  · change ∑ i, (Pi.single j δ : Fin (d+1) → ZMod q) i = δ
    simp

theorem total_kernel [NeZero q] [Fintype (total d q).ker] : Fintype.card (total d q).ker = q^d := by
  have h := kernel_card (total d q) fun δ => (total_free ∅ (by simp) δ).imp fun e h => h.2
  rw [ZMod.card,pow_succ,Nat.card_eq_fintype_card] at h
  exact Nat.eq_of_mul_eq_mul_right (NeZero.pos q) h

/-- The family with its three properties, for any batch numbers g. -/
theorem family_exists (hq : 2 ≤ q) (hd : 1 ≤ d) (hn : 0 < n) (g : Fin (d+1) → ℕ)
    (hg : ∀ i, 0 < g i) {f : ℕ} (hm : ∑ i, q*g i+f = m) (hk : d+1 ≤ m) (hkm : d+1+f ≤ m) :
    ∃ R : ZMod q → Fin n → Ballot m,
      (∀ s s', Agree (tableStats m d) (R s) (R s')) ∧
      (∀ s, ∀ X : Fin (d+1) → ℝ, (∀ i, 0 ≤ X i) → ∀ F ∈ soloFactors (R s), ∀ W : ℝ,
        n*((∑ i, X i*(q*g i))/((d+1+f:ℕ):ℝ)) ≤ W →
        (∀ i, (n/(q*g i:ℝ)+((q:ℝ)^(d-1)+1))*(later X i+(∑ i, X i*(q*g i))/((d+1+f:ℕ):ℝ)) ≤ W) →
          n*Rankings.gain X ≤ F*W) ∧
      (∀ X : Fin (d+1) → ℝ, (∀ i, 0 ≤ X i) → ∑ i, X i = 1 → ∀ β : ℝ, 0 ≤ β →
        (∀ i : Fin (d+1), (n/(q*g i:ℝ)+((q:ℝ)^(d-1)+1))*
          ((1-∑ j, if j ≤ i then X j else 0)/((i.val:ℝ)+1)) ≤ n*β) →
        0 < ∑ i, X i*(q*g i:ℝ) → ∃ l : Fin m → ℝ, Reading.lottery l ∧ ∀ s, ∀ Q : Fin n → Ballot m,
          Agree (tableStats m d) (R s) Q → ∀ u : Fin n → Fin m → ℝ, (∀ v, agrees (Q v) (u v)) →
            ∀ a, welfare u a ≤ (∑ i, X i*(q*g i)+m*β)*∑ c, l c*welfare u c) ∧
      ∀ p : Finset (Fin m) → ℝ, Law p →
        ∃ s, overlap p (sets hk (R s)) ≤ 1/(q:ℝ)+(q:ℝ)^d/n := by
  classical
  have : NeZero q := ⟨by omega⟩
  have hgz : ∀ i, NeZero (g i) := fun i => ⟨(hg i).ne'⟩
  have : Fintype (total d q).ker := Fintype.ofFinite _
  have hq0 : (0:ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hcard (i : Fin (d+1)) : Fintype.card (Batch (ZMod q) g i) = q*g i := by
    rw [batch_card,ZMod.card]
  have hker := total_kernel (d:=d) (q:=q)
  have hsize : n/q^d*Fintype.card (total d q).ker+n%q^d = n := by
    rw [hker,mul_comm]; exact Nat.div_add_mod n (q^d)
  obtain ⟨pos,hpos,hfill⟩ := slots_exist (H:=Batch (ZMod q) g) (f:=f) (m:=m) (by simpa only [hcard] using hm)
  let E : Fin n ≃ Crowd (n/q^d) (n%q^d) (total d q) := (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hsize])).symm
  choose r _ hr using fun s : ZMod q => total_free (d:=d) ∅ (by simp) s
  let h (s : ZMod q) (v : Fin n) : ∀ i, Batch (ZMod q) g i := lab (total d q) (r s) (E v)
  have hoften (s) (i) (b) : (often (h s) i b:ℝ) ≤ n/(q*g i:ℝ)+((q:ℝ)^(d-1)+1) := by
    have h1 := lab_count (total d q) total_free hd (r s) hsize i b
    have h2 : (univ.filter fun v => h s v i = b).card =
        (univ.filter fun j : Crowd (n/q^d) (n%q^d) (total d q) => lab (total d q) (r s) j i = b).card := by
      rw [← card_map E.toEmbedding]
      congr 1
      ext j
      simp [h,Finset.mem_map_equiv]
    rw [hcard,hker,ZMod.card] at h1
    unfold often
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    have h3 : ((q^d:ℕ):ℝ)/q = (q:ℝ)^(d-1) := by
      rw [div_eq_iff hq0.ne',← pow_succ,Nat.sub_add_cancel hd]; push_cast; rfl
    rw [h3]
    push_cast; rfl
  have hagree (s s') : Agree (tableStats m d) (fun v => shifted pos (h s v))
      fun v => shifted pos (h s' v) := by
    refine shifted_tables pos (h s) (h s') fun I hI => ?_
    obtain ⟨σ,hσ⟩ := lab_match (L:=n/q^d) (p:=n%q^d) (g:=g) (total d q) total_free (r s) (r s') I hI
    exact ⟨E.trans (σ.trans E.symm),fun v i hi => by simpa [h] using hσ (E v) i hi⟩
  have hXsum (X : Fin (d+1) → ℝ) : ∑ i, X i*(Fintype.card (Batch (ZMod q) g i):ℝ) =
      ∑ i, X i*(q*g i) := sum_congr rfl fun i _ => by rw [hcard]; push_cast; rfl
  refine ⟨fun s v => shifted pos (h s v),hagree,fun s X hX F hF W h1 h2 => ?_,
    fun X hX hs β hβ h1 h2 => ?_,fun p hp => ?_⟩
  · refine labels_hard hpos hfill (Nat.succ_pos d) hkm hn (h s) hX hF (by rwa [hXsum]) fun i b => ?_
    rw [hXsum]
    refine (mul_le_mul_of_nonneg_right (hoften s i b) ?_).trans (h2 i)
    refine add_nonneg (sum_nonneg fun j _ => ?_)
      (div_nonneg (sum_nonneg fun i _ => mul_nonneg (hX i) (by positivity)) (Nat.cast_nonneg _))
    split
    · exact div_nonneg (hX j) (by positivity)
    · exact le_rfl
  · obtain ⟨l,hl,h3⟩ := labels_rule (d:=d) hpos hk hd (by omega) hn (h 0) hX hs hβ (fun i b => by
      refine (mul_le_mul_of_nonneg_right (hoften 0 i b) ?_).trans (h1 i)
      refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
      rw [← hs]
      exact sum_le_sum fun j _ => by split; exacts [le_rfl,hX j]) (by rwa [hXsum])
    rw [hXsum] at h3
    exact ⟨l,hl,fun s Q hQ => h3 Q fun κ hκ => (hagree 0 s κ hκ).trans (hQ κ hκ)⟩
  · obtain ⟨s,hs⟩ := lab_hidden hpos hk (total d q) hn E r hr p hp
    refine ⟨s,hs.trans ?_⟩
    rw [ZMod.card]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hn'.le)
    exact_mod_cast (Nat.mod_lt n (by positivity)).le

/-- What is left of the optimal list tends to zero. -/
theorem left_tendsto : Tendsto left atTop (𝓝 0) := by
  have hanti : Antitone left := antitone_nat_of_succ_le fun i => by
    rw [left_succ]; linarith [x_pos (i+1)]
  have hlim := tendsto_atTop_ciInf hanti ⟨0,by rintro _ ⟨i,rfl⟩; exact (left_pos i).le⟩
  set ℓ := ⨅ i, left i
  have h0 : 0 ≤ ℓ := le_ciInf fun i => (left_pos i).le
  have hgap : Tendsto gap atTop (𝓝 0) := squeeze_zero (fun i => (gap_pos i).le) gap_small
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 (i N : ℕ) (hN : i ≤ N) : ((i:ℝ)+1)*(gap i-gap N) ≤ left i-left N := by
    rw [← tail_gap hN,mul_sum]
    have h2 : left i-left N = ∑ j ∈ Ico i N, x (j+1) := by
      unfold left
      rw [sum_Ico_eq_sub _ hN]; ring
    rw [h2]
    refine sum_le_sum fun j hj => ?_
    rw [mul_div_assoc',div_le_iff₀ (by positivity),mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (x_pos _).le
    have : (i:ℝ) ≤ j := Nat.cast_le.mpr (mem_Ico.mp hj).1
    linarith
  have h2 (i : ℕ) : left (i+1) ≤ left i-ℓ := by
    rw [left_gap]
    have h3 := ((hgap.const_sub (gap i)).const_mul ((i:ℝ)+1))
    have h4 := hlim.const_sub (left i)
    rw [sub_zero] at h3
    exact le_of_tendsto_of_tendsto h3 h4 (eventually_atTop.mpr ⟨i,fun N hN => h1 i N hN⟩)
  have h3 := le_of_tendsto_of_tendsto' (hlim.comp (tendsto_add_atTop_nat 1)) (hlim.sub_const ℓ) h2
  rw [sub_self] at h3
  rwa [le_antisymm h3 h0] at hlim

theorem gap_total (k : ℕ) : ∑ i ∈ range k, gap i ≤ 2 := by
  have h1 : ∑ i ∈ range k, gap i-k*gap k = 1-left k := by
    induction k with
    | zero => simp [left_zero]
    | succ k ih =>
      have h2 := gap_step k
      rw [div_eq_iff (by positivity)] at h2
      rw [sum_range_succ,left_succ]
      push_cast
      linarith
  have h2 := gap_small k
  rw [le_div_iff₀ (by positivity)] at h2
  have := left_pos k
  have := gap_pos k
  nlinarith

theorem paid_total (k : ℕ) : ∑ i ∈ range k, x (i+1)*gap i ≤ V 0 := by
  have h1 := optimal_sum k
  have h2 : ∑ i ∈ range k, x (i+1)*gap i = ∑ i ∈ range k, x (i+1)*left (i+1)/((i:ℝ)+1) :=
    sum_congr rfl fun i _ => by rw [left_gap]; field_simp
  rw [h2,h1]
  have := rate_pos k
  have : 0 ≤ Stationary.rate k*(left k)^2 := by positivity
  linarith

#print axioms JointRanks.Predict.family_exists
#print axioms JointRanks.Predict.left_tendsto
end JointRanks.Predict
