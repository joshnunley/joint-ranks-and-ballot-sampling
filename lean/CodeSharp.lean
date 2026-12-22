import Design
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.DegreeLT

/-! The overlap n^(-(k-d)/d) is best possible. Split all label words into cosets of a code
whose words are free on any d positions. The cosets give electorates with equal tables and
disjoint sets of first names. -/
noncomputable section
namespace JointRanks.Predict
open Finset Equiv Real JointRanks.Reading
variable {k m n d : ℕ}

/-- The law of the unordered first k names. -/
def sets (hk : k ≤ m) (P : Fin n → Ballot m) (S : Finset (Fin m)) : ℝ :=
  ((univ.filter fun v => heads hk (P v) = S).card:ℝ)/n

section
variable {A S : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup S] [Fintype S]

/-- Cosets of a code give the lower bound for predictions of the unordered set. -/
theorem coset_bound (φ : (Fin k → A) →+ S)
    (hφ : ∀ I : Finset (Fin k), I.card ≤ d → ∀ δ : S, ∃ e : Fin k → A, (∀ i ∈ I, e i = 0) ∧ φ e = δ)
    (hk : k ≤ m) (hm : k*Fintype.card A ≤ m) (hn : Nat.card φ.ker = n)
    (Q : (Fin n → Ballot m) → Finset (Fin m) → ℝ) (hQ : ∀ P, Law (Q P))
    (hT : ∀ P P', Agree (tableStats m d) P P' → Q P = Q P') :
    ∃ P, overlap (Q P) (sets hk P) ≤ 1/(Fintype.card S:ℝ) := by
  classical
  obtain ⟨pos,hpos,_⟩ := slots_exist (k:=k) (f:=m-k*Fintype.card A) (m:=m) (H:=fun _ => A)
    (by simp; omega)
  let E : Fin n ≃ φ.ker := (Finite.equivFinOfCardEq hn).symm
  choose r _ hr using fun s : S => hφ ∅ (by simp) s
  let lab (s : S) (v : Fin n) : Fin k → A := (E v:Fin k → A)+r s
  have hlab (s v) : φ (lab s v) = s := by
    simp only [lab,map_add]
    rw [(AddMonoidHom.mem_ker).mp (E v).2,zero_add,hr]
  let P (s : S) (v : Fin n) : Ballot m := shifted pos (lab s v)
  have hsame (s s') : Q (P s) = Q (P s') := by
    refine hT _ _ (shifted_tables pos (lab s) (lab s') fun I hI => ?_)
    obtain ⟨e,he,hδ⟩ := hφ I hI (s'-s)
    have hker : r s+e-r s' ∈ φ.ker := by
      rw [AddMonoidHom.mem_ker,map_sub,map_add,hr,hr,hδ]; abel
    refine ⟨E.trans ((Equiv.addRight ⟨_,hker⟩).trans E.symm),fun v i hi => ?_⟩
    simp only [lab,Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.coe_addRight,
      AddSubgroup.coe_add,Pi.add_apply,Pi.sub_apply,he i hi]
    abel
  obtain ⟨s₀⟩ : Nonempty S := ⟨0⟩
  let q := Q (P s₀)
  let F (s : S) : Finset (Finset (Fin m)) := univ.image fun v => heads hk (P s v)
  have hdis : ((univ : Finset S) : Set S).PairwiseDisjoint F := by
    intro s _ s' _ hne
    rw [Function.onFun,disjoint_left]
    intro T h1 h2
    obtain ⟨v,_,hv⟩ := mem_image.mp h1
    obtain ⟨v',_,hv'⟩ := mem_image.mp h2
    have h3 := heads_injective hpos hk (hv.trans hv'.symm)
    exact hne (by rw [← hlab s v,h3,hlab])
  have hover (s) : overlap (Q (P s)) (sets hk (P s)) ≤ ∑ T ∈ F s, q T := by
    unfold overlap
    rw [hsame s s₀]
    refine (sum_subset (subset_univ (F s)) fun T _ hT => ?_).ge.trans
      (sum_le_sum fun T _ => min_le_left _ _)
    have h0 : sets hk (P s) T = 0 := by
      unfold sets
      rw [filter_eq_empty_iff.mpr]
      · simp
      · intro v _ hv
        exact hT (mem_image.mpr ⟨v,mem_univ v,hv⟩)
    rw [h0]
    exact min_eq_right ((hQ _).1 T)
  have htotal : ∑ s, ∑ T ∈ F s, q T ≤ 1 := by
    rw [← sum_biUnion hdis,← (hQ (P s₀)).2]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun T _ _ => (hQ _).1 T
  have hS : (0:ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨s,_,hs⟩ := exists_le_of_sum_le (s:=(univ : Finset S)) (f:=fun s => ∑ T ∈ F s, q T)
    (g:=fun _ => 1/(Fintype.card S:ℝ)) ⟨s₀,mem_univ _⟩ (by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_one_div_cancel hS.ne']; exact htotal)
  exact ⟨P s,(hover s).trans hs⟩

omit [DecidableEq A] in
theorem kernel_card (φ : (Fin k → A) →+ S) (hφ : Function.Surjective φ) :
    Nat.card φ.ker*Fintype.card S = Fintype.card A^k := by
  have h1 := AddSubgroup.card_mul_index φ.ker
  rw [AddSubgroup.index_ker,AddMonoidHom.range_eq_top.mpr hφ] at h1
  have h2 : Nat.card (⊤ : AddSubgroup S) = Fintype.card S := by
    rw [AddSubgroup.card_top,Nat.card_eq_fintype_card]
  rw [h2] at h1
  rw [h1,Nat.card_eq_fintype_card]
  simp

end

/-- The two forms of the bound. -/
theorem power_form {q k d : ℕ} (hq : 0 < q) (hd : 0 < d) (hdk : d ≤ k) :
    1/((q^(k-d):ℕ):ℝ) = ((q^d:ℕ):ℝ)^(-(((k:ℝ)-d)/d)) := by
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  push_cast
  rw [← rpow_natCast,← rpow_natCast,← rpow_mul hq'.le,one_div,← rpow_neg hq'.le,Nat.cast_sub hdk]
  congr 1
  field_simp

/-- The bound is best possible for k = d+1 and every q ≥ 2, even for the unordered set. -/
theorem sum_sharp {q : ℕ} (hq : 2 ≤ q) (hd : 0 < d) (hm : (d+1)*q ≤ m) (hk : d+1 ≤ m)
    (Q : (Fin (q^d) → Ballot m) → Finset (Fin m) → ℝ) (hQ : ∀ P, Law (Q P))
    (hT : ∀ P P', Agree (tableStats m d) P P' → Q P = Q P') :
    ∃ P, overlap (Q P) (sets hk P) ≤ ((q^d:ℕ):ℝ)^(-((((d+1:ℕ):ℝ)-d)/d)) := by
  classical
  have : NeZero q := ⟨by omega⟩
  let φ : (Fin (d+1) → ZMod q) →+ ZMod q :=
    { toFun := fun z => ∑ i, z i, map_zero' := by simp, map_add' := fun x y => by simp [sum_add_distrib] }
  have hφ : ∀ I : Finset (Fin (d+1)), I.card ≤ d → ∀ δ : ZMod q,
      ∃ e : Fin (d+1) → ZMod q, (∀ i ∈ I, e i = 0) ∧ φ e = δ := by
    intro I hI δ
    obtain ⟨j,hj⟩ : ∃ j, j ∉ I := by
      by_contra hc
      push Not at hc
      have : I = univ := eq_univ_of_forall hc
      rw [this] at hI; simp at hI
    refine ⟨Pi.single j δ,fun i hi => ?_,?_⟩
    · rw [Pi.single_apply,if_neg]
      rintro rfl
      exact hj hi
    change ∑ i, (Pi.single j δ : Fin (d+1) → ZMod q) i = δ
    simp
  have hker := kernel_card φ fun δ => (hφ ∅ (by simp) δ).imp fun e h => h.2
  rw [ZMod.card,pow_succ] at hker
  obtain ⟨P,hP⟩ := coset_bound φ hφ hk (by rwa [ZMod.card])
    (Nat.eq_of_mul_eq_mul_right (by omega) hker) Q hQ hT
  refine ⟨P,hP.trans (le_of_eq ?_)⟩
  rw [ZMod.card,← power_form (by omega) hd (by omega)]
  simp

section
open Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The value at a point, or the coefficient of degree d-1 at infinity. -/
def value (d : ℕ) : Option F → F[X] →ₗ[F] F
  | some x => Polynomial.leval x
  | none => Polynomial.lcoeff F (d-1)

omit [Fintype F] in
/-- Polynomials of degree below d take any values at d points of the projective line. -/
theorem value_free (hd : 0 < d) {T : Finset (Option F)} (hT : T.card ≤ d) (w : Option F → F) :
    ∃ p ∈ degreeLT F d, ∀ t ∈ T, value d t p = w t := by
  classical
  let T' : Finset F := T.eraseNone
  by_cases h0 : none ∈ T
  · have hcard : T'.card ≤ d-1 := by
      have h1 : T'.card+1 ≤ T.card := by
        have : (T'.map Function.Embedding.some) ⊆ T.erase none := by
          intro t ht
          obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ht
          exact mem_erase.mpr ⟨by simp,mem_eraseNone.mp hx⟩
        have h2 := card_le_card this
        rw [card_map,card_erase_of_mem h0] at h2
        have := card_pos.mpr ⟨_,h0⟩
        omega
      omega
    let p₁ : F[X] := Lagrange.interpolate T' id fun x => w (some x)-w none*x^(d-1)
    have hp₁ : p₁.degree < ((d-1:ℕ):WithBot ℕ) :=
      (Lagrange.degree_interpolate_lt _ (Set.injOn_id _)).trans_le (by exact_mod_cast hcard)
    refine ⟨C (w none)*X^(d-1)+p₁,?_,fun t ht => ?_⟩
    · rw [mem_degreeLT]
      refine (degree_add_le _ _).trans_lt (max_lt ?_ (hp₁.trans_le ?_))
      · refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
        exact_mod_cast (show d-1 < d by omega)
      · exact_mod_cast (show d-1 ≤ d by omega)
    · rcases t with _ | x
      · simp only [value,lcoeff_apply,coeff_add,coeff_C_mul,coeff_X_pow,if_true,mul_one]
        rw [coeff_eq_zero_of_degree_lt hp₁,add_zero]
      · simp only [value,leval_apply,eval_add,eval_mul,eval_C,eval_pow,eval_X]
        have h2 := Lagrange.eval_interpolate_at_node (s:=T') (v:=id)
          (fun x => w (some x)-w none*x^(d-1)) (Set.injOn_id _) (mem_eraseNone.mpr ht)
        simp only [id_eq] at h2
        simp only [p₁,h2]
        ring
  · have hcard : T'.card ≤ d := by
      have : (T'.map Function.Embedding.some) ⊆ T := by
        intro t ht
        obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ht
        exact mem_eraseNone.mp hx
      have h2 := card_le_card this
      rw [card_map] at h2
      omega
    refine ⟨Lagrange.interpolate T' id fun x => w (some x),?_,fun t ht => ?_⟩
    · rw [mem_degreeLT]
      exact (Lagrange.degree_interpolate_lt _ (Set.injOn_id _)).trans_le (by exact_mod_cast hcard)
    · rcases t with _ | x
      · exact absurd ht h0
      · exact Lagrange.eval_interpolate_at_node (s:=T') (v:=id) (fun x => w (some x))
          (Set.injOn_id _) (mem_eraseNone.mpr ht)

omit [Fintype F] in
/-- A polynomial of degree below d is zero if it vanishes at d points of the line. -/
theorem value_zero (hd : 0 < d) {T : Finset (Option F)} (hT : d ≤ T.card) {p : F[X]}
    (hp : p ∈ degreeLT F d) (h : ∀ t ∈ T, value d t p = 0) : p = 0 := by
  classical
  rw [mem_degreeLT] at hp
  let T' : Finset F := T.eraseNone
  have hev (x) (hx : x ∈ T') : p.eval x = 0 := h (some x) (mem_eraseNone.mp hx)
  have hsub : T ⊆ insert none (T'.map Function.Embedding.some) := by
    intro t ht
    rcases t with _ | x
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (Finset.mem_map.mpr ⟨x,mem_eraseNone.mpr ht,rfl⟩)
  by_cases h0 : none ∈ T
  · have hc : p.coeff (d-1) = 0 := h none h0
    have hdeg : p.degree < ((d-1:ℕ):WithBot ℕ) := by
      rw [degree_lt_iff_coeff_zero] at hp ⊢
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with h1 | h1
      · rw [← h1]; exact hc
      · exact hp j (by omega)
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero T' (hdeg.trans_le ?_) hev
    have h1 := card_le_card hsub
    have h2 := card_insert_le none (T'.map Function.Embedding.some)
    rw [card_map] at h2
    exact_mod_cast (show d-1 ≤ T'.card by omega)
  · refine eq_zero_of_degree_lt_of_eval_finset_eq_zero T' (hp.trans_le ?_) hev
    have h1 : T ⊆ T'.map Function.Embedding.some := fun t ht => by
      rcases mem_insert.mp (hsub ht) with rfl | h2
      · exact absurd ht h0
      · exact h2
    have h2 := card_le_card h1
    rw [card_map] at h2
    exact_mod_cast hT.trans h2

end

/-- The bound is best possible when q is a prime power and k ≤ q+1. -/
theorem field_sharp {q : ℕ} (hq : IsPrimePow q) (hd : 0 < d) (hdk : d < k) (hkq : k ≤ q+1)
    (hm : k*q ≤ m) (hk : k ≤ m) (Q : (Fin (q^d) → Ballot m) → Finset (Fin m) → ℝ)
    (hQ : ∀ P, Law (Q P)) (hT : ∀ P P', Agree (tableStats m d) P P' → Q P = Q P') :
    ∃ P, overlap (Q P) (sets hk P) ≤ ((q^d:ℕ):ℝ)^(-(((k:ℝ)-d)/d)) := by
  classical
  obtain ⟨p,e,hp,he,hpe⟩ := (isPrimePow_nat_iff q).mp hq
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p e
  have : Fintype F := Fintype.ofFinite F
  have hF : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card p e he.ne',hpe]
  have hq0 : 0 < q := hq.pos
  obtain ⟨pt⟩ : Nonempty (Fin k ↪ Option F) := by
    rw [Function.Embedding.nonempty_iff_card_le,Fintype.card_option,hF,Fintype.card_fin]
    exact hkq
  let ev : Polynomial.degreeLT F d →ₗ[F] (Fin k → F) :=
    (LinearMap.pi fun i => value d (pt i)).comp (Submodule.subtype _)
  have hev : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro c hc
    refine Subtype.ext (value_zero hd (T:=univ.map pt) (by simp; omega) c.2 fun t ht => ?_)
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp ht
    exact congrFun hc i
  let W := LinearMap.range ev
  have : Fintype ((Fin k → F) ⧸ W) := Fintype.ofFinite _
  let φ : (Fin k → F) →+ (Fin k → F) ⧸ W := W.mkQ.toAddMonoidHom
  have hφ : ∀ I : Finset (Fin k), I.card ≤ d → ∀ δ : (Fin k → F) ⧸ W,
      ∃ e : Fin k → F, (∀ i ∈ I, e i = 0) ∧ φ e = δ := by
    intro I hI δ
    obtain ⟨w,rfl⟩ := W.mkQ_surjective δ
    obtain ⟨c,hc,hcw⟩ := value_free (F:=F) hd (T:=I.map pt) (by simpa using hI)
      fun t => if h : ∃ i, pt i = t then w h.choose else 0
    refine ⟨w-ev ⟨c,hc⟩,fun i hi => ?_,?_⟩
    · have h1 := hcw (pt i) (Finset.mem_map_of_mem pt hi)
      have h2 : ∃ j, pt j = pt i := ⟨i,rfl⟩
      rw [dif_pos h2,pt.injective h2.choose_spec] at h1
      change w i-value d (pt i) c = 0
      rw [h1,sub_self]
    · change W.mkQ (w-ev ⟨c,hc⟩) = W.mkQ w
      rw [map_sub,sub_eq_self]
      exact (Submodule.Quotient.mk_eq_zero W).mpr ⟨_,rfl⟩
  have hW : Nat.card φ.ker = q^d := by
    have h1 : Nat.card φ.ker = Nat.card W := by
      refine Nat.card_congr (Equiv.subtypeEquivRight fun z => ?_)
      exact (Submodule.Quotient.mk_eq_zero W)
    rw [h1,← Nat.card_congr (LinearEquiv.ofInjective ev hev).toEquiv,
      Nat.card_congr (Polynomial.degreeLTEquiv F d).toEquiv,Nat.card_eq_fintype_card,
      Fintype.card_fun,hF,Fintype.card_fin]
  have hker := kernel_card φ W.mkQ_surjective
  rw [hW,hF] at hker
  obtain ⟨P,hP⟩ := coset_bound φ hφ hk (by rwa [hF]) hW Q hQ hT
  refine ⟨P,hP.trans (le_of_eq ?_)⟩
  have h2 : Fintype.card ((Fin k → F) ⧸ W) = q^(k-d) := by
    refine Nat.eq_of_mul_eq_mul_left (pow_pos hq0 d) ?_
    rw [hker,← pow_add,Nat.add_sub_cancel' hdk.le]
  rw [h2,power_form hq0 hd hdk.le]

#print axioms JointRanks.Predict.sum_sharp
#print axioms JointRanks.Predict.field_sharp
end JointRanks.Predict
