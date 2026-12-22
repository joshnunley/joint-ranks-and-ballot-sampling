import FiniteProgram

/-! The restricted supremum is the value of the finite linear program. A solution is rounded to
whole numbers of lists and names on a large scale. Cyclic copies keep the names of each list
distinct. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real JointRanks.Reading JointRanks.Rankings
variable {r K : ℕ} {μ : ℝ}

/-- The occurrences demanded by n lists can be shared among names that offer enough of them. -/
theorem exists_share {G : Type} [Fintype G] [DecidableEq G] (g q : G → ℕ) {n : ℕ}
    (h : n ≤ ∑ c, g c*q c) : ∃ φ : Fin n → (Σ c, Fin (g c)), ∀ a,
      (univ.filter fun v => φ v = a).card ≤ q a.1 := by
  classical
  have hc : Fintype.card (Fin n) ≤ Fintype.card (Σ a : (Σ c, Fin (g c)), Fin (q a.1)) := by
    rw [Fintype.card_fin,Fintype.card_sigma,Fintype.sum_sigma]
    simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun v => (e v).1,fun a => ?_⟩
  have h1 : (univ.filter fun v => (e v).1 = a).map e ⊆
      (univ : Finset (Fin (q a.1))).map
        (Function.Embedding.sigmaMk (β:=fun a : (Σ c, Fin (g c)) => Fin (q a.1)) a) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
    have hv2 := (mem_filter.mp hv).2
    generalize e v = y at hv2 ⊢
    obtain ⟨b,i⟩ := y
    dsimp only at hv2
    subst hv2
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
  simpa using card_le_card h1

/-- A solution in whole numbers, with extra empty lists, gives a possible mean return. -/
theorem whole_build [NeZero r] (n : Kind r K → ℕ) (g : Group r K → ℕ) (E : ℕ) (hE : 0 < E)
    (hg : ∀ c, g c ≠ 0 → Valid c)
    (hs : ∀ t i, 0 < later (amount t) i → n t ≤ ∑ c, g c*(c (t,i)).val)
    (hb : r*∑ c, (g c:ℝ)*((price c:ℝ)/K) ≤ μ*(r*∑ t, (n t:ℝ)+E)) :
    (r*∑ t, (n t:ℝ)*gain (amount t))/(r*∑ t, (n t:ℝ)+E) ∈ coarse r K μ := by
  classical
  have hφ (t : Kind r K) (i : Fin r) (h : 0 < later (amount t) i) := 
    exists_share g (fun c => (c (t,i)).val) (hs t i h)
  choose φ hφ using hφ
  have hzero (i : Fin r) : later (fun _ : Fin r => (0:ℝ)) i = 0 := by simp [later]
  have hL (t : Kind r K) (i) : 0 ≤ later (amount t) i := later_nonneg (amount_nonneg t) i
  let f : ((Σ t, Fin (n t)) × Fin r) ⊕ Fin E → Fin r → ℝ :=
    Sum.elim (fun x => amount x.1.1) fun _ _ => 0
  let name : ((Σ t, Fin (n t)) × Fin r) ⊕ Fin E → Fin r →
      Option ((Σ c, Fin (g c)) × Fin r) :=
    Sum.elim (fun x i => if h : 0 < later (amount x.1.1) i then
      some (φ x.1.1 i h x.1.2,x.2+i) else none) fun _ _ => none
  let z : Option ((Σ c, Fin (g c)) × Fin r) → ℝ := fun a => a.elim 0 fun a => (price a.1.1:ℝ)/K
  have : Nonempty (((Σ t, Fin (n t)) × Fin r) ⊕ Fin E) := ⟨.inr ⟨0,hE⟩⟩
  have hcard : (Fintype.card (((Σ t, Fin (n t)) × Fin r) ⊕ Fin E):ℝ) = r*∑ t, (n t:ℝ)+E := by
    simp [Fintype.card_sigma,mul_comm]
  have hgain : ∑ v, gain (f v) = r*∑ t, (n t:ℝ)*gain (amount t) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma]
    simp only [f,Sum.elim_inl,Sum.elim_inr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have : gain (fun _ : Fin r => (0:ℝ)) = 0 := by simp [gain]
    rw [this,mul_zero,add_zero,mul_sum]
    exact sum_congr rfl fun t _ => by ring
  rw [← hcard,← hgain]
  refine coarse_build f name z ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (x | x) i
    exacts [amount_nonneg _ i,le_rfl]
  · rintro (x | x) i
    exacts [⟨_,rfl⟩,⟨0,by simp [f]⟩]
  · rintro (x | x) i j hi hj hij
    · have hi' : 0 < later (amount x.1.1) i := hi
      have hj' : 0 < later (amount x.1.1) j := hj
      simp only [name,Sum.elim_inl,dif_pos hi',dif_pos hj',Option.some.injEq,Prod.mk.injEq] at hij
      exact add_left_cancel hij.2
    · exact absurd hi (by simp only [f,Sum.elim_inr]; rw [hzero]; exact lt_irrefl _)
  · rintro (_ | a)
    · exact le_rfl
    · change 0 ≤ (price a.1.1:ℝ)/K; positivity
  · rintro (x | x) i hi
    · have hi' : 0 < later (amount x.1.1) i := hi
      simp only [name,Sum.elim_inl,dif_pos hi',f,z,Option.elim_some]
      have h1 := hφ x.1.1 i hi' (φ x.1.1 i hi' x.1.2)
      have h2 : 0 < (univ.filter fun v => φ x.1.1 i hi' v = φ x.1.1 i hi' x.1.2).card :=
        card_pos.mpr ⟨x.1.2,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
      have h3 := price_ge (φ x.1.1 i hi' x.1.2).1 (x.1.1,i) (h2.trans_le h1)
      unfold amount
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h3) (Nat.cast_nonneg K)
    · exact absurd hi (by simp only [f,Sum.elim_inr]; rw [hzero]; exact lt_irrefl _)
  · intro a
    rw [Fintype.sum_sum_type]
    refine (add_le_of_nonpos_right (sum_eq_zero fun x _ => sum_eq_zero fun i _ => by
        simp only [f,Sum.elim_inr,hzero,ite_self]).le).trans ?_
    rcases a with _ | ⟨⟨c,m⟩,w⟩
    · refine (sum_eq_zero fun x _ => sum_eq_zero fun i _ => ?_).le.trans zero_le_one
      by_cases h : 0 < later (amount x.1.1) i
      · simp [name,h]
      · have : later (amount x.1.1) i = 0 := le_antisymm (not_lt.mp h) (hL _ i)
        simp [f,this]
    · have hv : Valid c := hg c (Fin.pos m).ne'
      refine le_trans ?_ hv
      rw [Fintype.sum_prod_type,Fintype.sum_sigma,Fintype.sum_prod_type]
      refine sum_le_sum fun t _ => ?_
      refine (sum_congr rfl fun q _ => sum_comm).le.trans ?_
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      by_cases h : 0 < later (amount t) i
      · calc _ = ∑ q, if φ t i h q = ⟨c,m⟩ then later (amount t) i else 0 := by
              refine sum_congr rfl fun q _ => ?_
              simp only [name,f,Sum.elim_inl,dif_pos h,Option.some.injEq,Prod.mk.injEq]
              by_cases hq : φ t i h q = ⟨c,m⟩
              · simp only [hq,true_and,if_true,← eq_sub_iff_add_eq]
                simp
              · simp [hq]
          _ = ((univ.filter fun q => φ t i h q = ⟨c,m⟩).card:ℝ)*later (amount t) i := by
              rw [← sum_filter,sum_const,nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hφ t i h ⟨c,m⟩)) h.le
      · have h0 : later (amount t) i = 0 := le_antisymm (not_lt.mp h) (hL _ i)
        simp [f,h0]
  · rw [hcard,Fintype.sum_option,Fintype.sum_prod_type,Fintype.sum_sigma]
    refine le_trans (le_of_eq ?_) hb
    simp only [z,Option.elim_none,Option.elim_some,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,zero_add]
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by ring

theorem limit_ratio {r S E G h : ℝ} (hr : 0 < r)
    (H : ∀ M : ℕ, r*(M*h-G) ≤ S*(r*M+E)) : h ≤ S := by
  by_contra hlt
  push Not at hlt
  have hd : 0 < r*(h-S) := mul_pos hr (sub_pos.mpr hlt)
  obtain ⟨M,hM⟩ := exists_nat_gt ((S*E+r*G)/(r*(h-S)))
  rw [div_lt_iff₀ hd] at hM
  linarith [H M]

/-- Rounding a solution at scale M. -/
theorem scaled_share [NeZero r] (hμ : 0 < μ) (hK : 0 < K) {p : Kind r K → ℝ}
    {x : Group r K → ℝ} (h : Feasible μ p x) {S B T : ℝ} {E : ℕ} (hS : S = coarseShare r K μ)
    (hB : B = ∑ c : Group r K, (price c:ℝ)/K) (hT : T = ∑ _t : Kind r K, (1:ℝ)) (hE0 : 0 < E)
    (hE : r*(B/μ+T) ≤ E) (M : ℕ) :
    r*(M*∑ t, p t*gain (amount t)-∑ t : Kind r K, gain (amount t)) ≤ S*(r*M+E) := by
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_neZero r)
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact le_csSup ((returns_bounded μ).mono (coarse_returns r K μ)) (coarse_zero hμ.le)
  have hM0 : (0:ℝ) ≤ M := Nat.cast_nonneg M
  let n (t : Kind r K) : ℕ := ⌊M*p t⌋₊
  let g (c : Group r K) : ℕ := ⌈M*x c⌉₊
  have hn1 (t) : (n t:ℝ) ≤ M*p t := Nat.floor_le (mul_nonneg hM0 (h.lists t))
  have hn2 (t) : M*p t-1 ≤ n t := (Nat.sub_one_lt_floor _).le
  have hg1 (c) : M*x c ≤ g c := Nat.le_ceil _
  have hg2 (c) : (g c:ℝ) ≤ M*x c+1 := (Nat.ceil_lt_add_one (mul_nonneg hM0 (h.names c))).le
  have hg3 (c) (hc : g c ≠ 0) : Valid c := by
    by_contra hv
    exact hc (by simp [g,h.valid c hv])
  clear_value n g
  have hsum1 : ∑ t, (n t:ℝ) ≤ M := by
    calc _ ≤ ∑ t, M*p t := sum_le_sum fun t _ => hn1 t
      _ = M := by rw [← mul_sum,h.total,mul_one]
  have hsum2 : M-T ≤ ∑ t, (n t:ℝ) := by
    calc _ = ∑ t, (M*p t-1) := by rw [sum_sub_distrib,← mul_sum,h.total,mul_one,hT]
      _ ≤ _ := sum_le_sum fun t _ => hn2 t
  have hneed (t) (i) (hi : 0 < later (amount t) i) : n t ≤ ∑ c, g c*(c (t,i)).val := by
    have h1 : (n t:ℝ) ≤ ∑ c, (g c:ℝ)*((c (t,i)).val:ℝ) := by
      refine (hn1 t).trans ?_
      rw [← h.supply (t,i) hi,mul_sum]
      refine sum_le_sum fun c _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hg1 c) (Nat.cast_nonneg _)
    exact_mod_cast h1
  have hcost : ∑ c, (g c:ℝ)*((price c:ℝ)/K) ≤ M*μ+B := by
    calc _ ≤ ∑ c, (M*(x c*((price c:ℝ)/K))+(price c:ℝ)/K) := sum_le_sum fun c _ => by
          have h1 : (0:ℝ) ≤ (price c:ℝ)/K := by positivity
          have h2 := mul_le_mul_of_nonneg_right (hg2 c) h1
          linarith
      _ = M*∑ c, x c*((price c:ℝ)/K)+B := by rw [sum_add_distrib,← mul_sum,hB]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h.budget hM0) le_rfl
  have hsize : r*∑ t, (n t:ℝ)+E ≤ r*M+E :=
    add_le_add (mul_le_mul_of_nonneg_left hsum1 hr'.le) le_rfl
  have hroom : r*∑ c, (g c:ℝ)*((price c:ℝ)/K) ≤ μ*(r*∑ t, (n t:ℝ)+E) := by
    calc _ ≤ r*(M*μ+B) := mul_le_mul_of_nonneg_left hcost hr'.le
      _ = μ*(r*(M-T)+r*(B/μ+T)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hsum2 hr'.le) hE) hμ.le
  have h1 := le_csSup ((returns_bounded μ).mono (coarse_returns r K μ))
    (whole_build n g E hE0 hg3 hneed hroom)
  have hD : 0 < r*∑ t, (n t:ℝ)+E := by
    have h2 : (0:ℝ) < E := Nat.cast_pos.mpr hE0
    have h3 : 0 ≤ ∑ t, (n t:ℝ) := sum_nonneg fun t _ => Nat.cast_nonneg _
    positivity
  rw [div_le_iff₀ hD] at h1
  have h2 : M*∑ t, p t*gain (amount t)-∑ t : Kind r K, gain (amount t) ≤
      ∑ t, (n t:ℝ)*gain (amount t) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun t _ => ?_
    have := mul_le_mul_of_nonneg_right (hn2 t) (gain_nonneg (amount_nonneg t))
    linarith
  refine (mul_le_mul_of_nonneg_left h2 hr'.le).trans (h1.trans ?_)
  rw [hS] at hS0 ⊢
  exact mul_le_mul_of_nonneg_left hsize hS0

/-- Every solution of the program is approached by the mean returns of short lists. -/
theorem feasible_share (hμ : 0 < μ) (hK : 0 < K) {p : Kind r K → ℝ} {x : Group r K → ℝ}
    (h : Feasible μ p x) : ∑ t, p t*gain (amount t) ≤ coarseShare r K μ := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine le_trans (le_of_eq (sum_eq_zero fun t _ => ?_))
      (le_csSup ((returns_bounded μ).mono (coarse_returns 0 K μ)) (coarse_zero hμ.le))
    simp [gain]
  have : NeZero r := ⟨hr.ne'⟩
  refine limit_ratio (Nat.cast_pos.mpr hr) (scaled_share hμ hK h rfl rfl rfl (Nat.succ_pos _)
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))))

/-- The restricted supremum is the value of the finite linear program. -/
theorem program_value (hμ : 0 < μ) (hK : 0 < K) : coarseShare r K μ = program r K μ := by
  have hne : {h | ∃ (p : Kind r K → ℝ) (x : Group r K → ℝ), Feasible μ p x ∧
      h = ∑ t, p t*gain (amount t)}.Nonempty := by
    obtain ⟨p,x,h1,h2⟩ := coarse_feasible hK (coarse_zero (r:=r) (K:=K) hμ.le)
    exact ⟨0,p,x,h1,h2⟩
  have hbd : ∀ y ∈ {h | ∃ (p : Kind r K → ℝ) (x : Group r K → ℝ), Feasible μ p x ∧
      h = ∑ t, p t*gain (amount t)}, y ≤ coarseShare r K μ := by
    rintro _ ⟨p,x,h,rfl⟩
    exact feasible_share hμ hK h
  refine le_antisymm (csSup_le ⟨0,coarse_zero hμ.le⟩ fun y hy => ?_) (csSup_le hne hbd)
  exact le_csSup ⟨_,hbd⟩ (coarse_feasible hK hy)

/-- The error of the finite program for the limit function. -/
theorem program_error (hμ : 0 < μ) (hK : 0 < K) :
    0 ≤ share μ-program r K μ ∧ share μ-program r K μ ≤ √(2*μ/(r+1))+H r/K := by
  rw [← program_value hμ hK]
  exact coarse_error hμ r hK

#print axioms JointRanks.Templates.program_value
#print axioms JointRanks.Templates.program_error
end JointRanks.Templates
