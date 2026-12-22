import Solo

/-! The structure of an electorate whose cost is close to 2√(Cm). At every fixed position
almost all ballots have a name of the same frequency, and different positions use different
names. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real Filter Topology JointRanks.Reading JointRanks.Rankings JointRanks.Stationary
variable {m n : ℕ}

/-- The number of ballots with name a at position i. -/
def count (R : Fin n → Ballot m) (i a : Fin m) : ℕ := (univ.filter fun v => R v i = a).card

/-- One error tolerance for the first r positions. -/
theorem tolerances (r r' : ℕ) {e : ℝ} (he : 0 < e) : ∃ η > 0, η ≤ 1 ∧ r'*η*3 ≤ e ∧
    (∀ j < r', η ≤ x (j+1)) ∧ ∀ i < r, 2*η ≤ x (i+1) ∧ 2*η ≤ x i-x (i+1) ∧ 2*η ≤ x (i+1)-x (i+2) := by
  have ev {c : ℝ} (hc : 0 < c) : ∀ᶠ η in 𝓝[>] (0:ℝ), η ≤ c := by
    filter_upwards [Ioo_mem_nhdsGT hc] with η h using h.2.le
  have h1 : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ j ∈ range r', η ≤ x (j+1) :=
    (eventually_all_finset _).mpr fun j _ => ev (x_pos _)
  have h2 : ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ i ∈ range r,
      2*η ≤ x (i+1) ∧ 2*η ≤ x i-x (i+1) ∧ 2*η ≤ x (i+1)-x (i+2) := by
    refine (eventually_all_finset _).mpr fun i _ => ?_
    have a1 := x_pos (i+1)
    have a2 := x_anti i
    have a3 := x_anti (i+1)
    filter_upwards [ev (half_pos a1),ev (half_pos (sub_pos.mpr a2)),ev (half_pos (sub_pos.mpr a3))]
      with η b1 b2 b3
    exact ⟨by linarith,by linarith,by linarith⟩
  have h3 : ∀ᶠ η in 𝓝[>] (0:ℝ), η ≤ e/(3*((r':ℝ)+1)) := ev (by positivity)
  have h0 : ∀ᶠ η in 𝓝[>] (0:ℝ), 0 < η := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with η h using h.1
  obtain ⟨η,b0,b1,b2,b3,b4⟩ := (h0.and ((ev one_pos).and (h1.and (h2.and h3)))).exists
  refine ⟨η,b0,b1,?_,fun j hj => b2 j (mem_range.mpr hj),fun i hi => b3 i (mem_range.mpr hi)⟩
  rw [le_div_iff₀ (by positivity)] at b4
  nlinarith

/-- Few ballots have a name of the wrong frequency at one position. -/
theorem wrong_few {A : Fin n → Fin m} {G : Finset (Fin n)} {ε D Y : ℝ} {y U : Fin m → ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hD : 0 < D) (hY : 0 < Y) (hy : ∀ a, 0 ≤ y a) (hU : ∀ a, U a ≤ 1)
    (h : ∀ v ∈ G, Y ≤ y (A v) ∧ |U (A v)-((G.filter fun w => A w = A v).card:ℝ)*D| ≤
      ((G.filter fun w => A w = A v).card:ℝ)*(ε/4*D)) :
    ((G.filter fun v => ¬|((univ.filter fun w => A w = A v).card:ℝ)*D-1| ≤ ε).card:ℝ) ≤
      4/ε*(n-G.card)+2/(D*Y*ε)*∑ a, y a*(1-U a) := by
  classical
  let g (a : Fin m) : ℕ := (G.filter fun w => A w = a).card
  let f (a : Fin m) : ℕ := (univ.filter fun w => A w = a).card
  have hgf (a) : (g a:ℝ) ≤ f a := Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (subset_univ G)))
  have hG : ∑ a, (g a:ℝ) = G.card := by
    rw [← Nat.cast_sum]
    exact_mod_cast (card_eq_sum_card_fiberwise (f:=A) (s:=G) (t:=univ) (by simp)).symm
  have hn : ∑ a, (f a:ℝ) = n := by
    rw [← Nat.cast_sum]
    have := (card_eq_sum_card_fiberwise (f:=A) (s:=univ) (t:=univ) (by simp)).symm
    rw [card_univ,Fintype.card_fin] at this
    exact_mod_cast this
  have hleft : ((G.filter fun v => ¬|(f (A v):ℝ)*D-1| ≤ ε).card:ℝ) =
      ∑ a, if ¬|(f a:ℝ)*D-1| ≤ ε then (g a:ℝ) else 0 := by
    rw [card_eq_sum_card_fiberwise (f:=A) (t:=univ) (by simp)]
    push_cast
    refine sum_congr rfl fun a _ => ?_
    rw [filter_filter]
    split
    · rename_i ha
      congr 2
      ext v
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,by rw [h.2]; exact ha,h.2⟩⟩
    · rename_i ha
      rw [Nat.cast_eq_zero,card_eq_zero,filter_eq_empty_iff]
      rintro v _ ⟨h1,rfl⟩
      exact ha h1
  change ((G.filter fun v => ¬|(f (A v):ℝ)*D-1| ≤ ε).card:ℝ) ≤ _
  rw [hleft,← hG,← hn,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have e1 : 0 ≤ 4/ε*((f a:ℝ)-g a) := mul_nonneg (by positivity) (sub_nonneg.mpr (hgf a))
  have e2 : 0 ≤ 2/(D*Y*ε)*(y a*(1-U a)) :=
    mul_nonneg (by positivity) (mul_nonneg (hy a) (sub_nonneg.mpr (hU a)))
  split
  swap
  · positivity
  rename_i ha
  rcases Nat.eq_zero_or_pos (g a) with h0 | h0
  · have h3 := add_nonneg e1 e2
    rw [h0,Nat.cast_zero] at h3 ⊢
    exact h3
  obtain ⟨v,hv⟩ := card_pos.mp h0
  obtain ⟨hvG,rfl⟩ := mem_filter.mp hv
  obtain ⟨hyv,hUv⟩ := h v hvG
  change |U (A v)-(g (A v):ℝ)*D| ≤ (g (A v):ℝ)*(ε/4*D) at hUv
  have hu1 := hU (A v)
  have hgf' := hgf (A v)
  have hy0 := hy (A v)
  generalize (g (A v):ℝ) = p at *
  generalize (f (A v):ℝ) = q at *
  generalize U (A v) = c at *
  generalize y (A v) = b at *
  have hp0 : 0 ≤ p*D ∨ p*D < 0 := le_or_gt 0 _
  obtain ⟨c1,c2⟩ := abs_le.mp hUv
  have c3 : p*D*(1-ε/4) ≤ 1 := by linarith [show p*(ε/4*D) = p*D*(ε/4) by ring]
  have c4 : p*D ≤ 1+ε/2 := by
    have : 1 ≤ (1+ε/2)*(1-ε/4) := by nlinarith
    have h1 : 0 < 1-ε/4 := by linarith
    exact le_of_mul_le_mul_right (c3.trans this) h1
  rcases lt_or_ge (1+ε) (q*D) with h1 | h1
  · have h2 : p ≤ 4/ε*(q-p) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hε]
      refine le_of_mul_le_mul_right ?_ hD
      nlinarith
    linarith
  · have h2 : q*D < 1-ε := by
      by_contra hc
      push Not at hc
      exact ha (abs_le.mpr ⟨by linarith,by linarith⟩)
    have h3 : p*D < 1-ε := (mul_le_mul_of_nonneg_right hgf' hD.le).trans_lt h2
    have h4 : c ≤ 1-ε/2 := by
      have h5 : c ≤ p*D*(1+ε/4) := by linarith [show p*(ε/4*D) = p*D*(ε/4) by ring]
      have h6 : p*D*(1+ε/4) ≤ (1-ε)*(1+ε/4) := mul_le_mul_of_nonneg_right h3.le (by positivity)
      nlinarith
    have h5 : Y*(ε/2) ≤ b*(1-c) := mul_le_mul hyv (by linarith) (by positivity) hy0
    have h6 : p ≤ 2/(D*Y*ε)*(b*(1-c)) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
      nlinarith [mul_pos hY hε,mul_le_mul_of_nonneg_right h3.le (mul_pos hY hε).le]
    linarith

/-- Ballots that pass a test at each of the first r positions. -/
theorem pass_all {G : Finset (Fin n)} {r : ℕ} {B : ℝ} (p : Fin m → Fin n → Prop)
    [∀ i v, Decidable (p i v)] (hB : 0 ≤ B)
    (h : ∀ i : Fin m, i.val < r → ((G.filter fun v => ¬p i v).card:ℝ) ≤ B) :
    (G.card:ℝ) ≤ (G.filter fun v => ∀ i : Fin m, i.val < r → p i v).card+r*B := by
  classical
  have h2 : G ⊆ (G.filter fun v => ∀ i : Fin m, i.val < r → p i v) ∪
      (univ.filter fun i : Fin m => i.val < r).biUnion fun i => G.filter fun v => ¬p i v := by
    intro v hv
    rw [mem_union]
    by_cases h4 : ∀ i : Fin m, i.val < r → p i v
    · exact .inl (mem_filter.mpr ⟨hv,h4⟩)
    · right
      push Not at h4
      obtain ⟨i,hi,h5⟩ := h4
      exact mem_biUnion.mpr ⟨i,by simpa using hi,mem_filter.mpr ⟨hv,h5⟩⟩
  have h3 := (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h4 : ((univ.filter fun i : Fin m => i.val < r).card:ℝ) ≤ r := by
    rw [Fin.card_filter_val_lt]; exact Nat.cast_le.mpr (min_le_right _ _)
  have h5 : ∑ i ∈ univ.filter fun i : Fin m => i.val < r, ((G.filter fun v => ¬p i v).card:ℝ) ≤ r*B := by
    refine (sum_le_sum fun i hi => h i (by simpa using hi)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right h4 hB
  have h6 : (G.card:ℝ) ≤ (G.filter fun v => ∀ i : Fin m, i.val < r → p i v).card+
      ∑ i ∈ univ.filter fun i : Fin m => i.val < r, ((G.filter fun v => ¬p i v).card:ℝ) := by
    exact_mod_cast h3
  linarith

theorem gap_antitone : Antitone gap := antitone_nat_of_succ_le fun i => (gap_anti i).le

section
variable {μ t η e : ℝ} {R : Fin n → Ballot m} {z : Fin m → ℝ} {s : Fin n → Fin m → ℝ} {r' : ℕ}

/-- The unused capacity when most lists are good. -/
theorem Fits.unused_small (h : Fits μ R z s) (ht : 0 < t) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηx : ∀ j < r', η ≤ x (j+1)) (hμ : t*(μ*n) = n*V 0/t)
    (he1 : gap r'+r'*η*3 ≤ e) (hmiss : (n:ℝ)-(good t η r' R z s).card ≤ e*n) :
    ∑ a, t*z a*(1-∑ v, later (cut t η r' R z s v) ((R v).symm a)) ≤ n*(e*(V 0+1))/t := by
  classical
  have hC := value_pos
  refine (h.cut_defect ht hη hη1 hηx).trans ?_
  have hGn : ((good t η r' R z s).card:ℝ) ≤ n := by
    exact_mod_cast (card_le_univ (good t η r' R z s)).trans (by simp)
  generalize ((good t η r' R z s).card:ℝ) = G at hmiss hGn ⊢
  rw [hμ,mul_div_assoc',← sub_div]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h1 : 0 ≤ gap r'+r'*η*3 := by have := gap_pos r'; positivity
  have h2 : G*(gap r'+r'*η*3) ≤ n*e := mul_le_mul hGn he1 h1 (Nat.cast_nonneg n)
  have h3 := mul_le_mul_of_nonneg_right hmiss hC.le
  linarith [show (n:ℝ)*V 0-G*(V 0-gap r'-r'*η*3) = (n-G)*V 0+G*(gap r'+r'*η*3) by ring]

/-- Few good ballots have a name of the wrong frequency at one position. -/
theorem Fits.wrong_position (h : Fits μ R z s) (ht : 0 < t) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηx : ∀ j < r', η ≤ x (j+1)) (hμ : t*(μ*n) = n*V 0/t)
    (he1 : gap r'+r'*η*3 ≤ e) (hmiss : (n:ℝ)-(good t η r' R z s).card ≤ e*n)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {r : ℕ} (hrr : r ≤ r') (he2 : e ≤ ε/4*gap r) {i : Fin m}
    (hi : i.val < r) (hηi : 2*η ≤ x (i.val+1) ∧ 2*η ≤ x i.val-x (i.val+1) ∧
      2*η ≤ x (i.val+1)-x (i.val+2)) :
    (((good t η r' R z s).filter fun v => ¬|(count R i (R v i):ℝ)*(gap i.val/t)-1| ≤ ε).card:ℝ) ≤
      (4/ε+4*(V 0+1)/(gap r*x (r+1)*ε))*(e*n) := by
  classical
  have hC := value_pos
  have hdef := h.unused_small ht hη hη1 hηx hμ he1 hmiss
  have hgr0 := gap_pos r
  have hxr0 := x_pos (r+1)
  have hgi := gap_pos i.val
  have hxi := x_pos (i.val+1)
  have hgr : gap r ≤ gap i.val := gap_antitone hi.le
  have hxr : x (r+1) ≤ x (i.val+1) := x_antitone.antitone (by omega)
  have hen : 0 ≤ e*n := by
    have : 0 ≤ (n:ℝ)-(good t η r' R z s).card :=
      sub_nonneg.mpr (by exact_mod_cast (card_le_univ (good t η r' R z s)).trans (by simp))
    linarith
  obtain ⟨t1,t2,t3⟩ := hηi
  refine (wrong_few (A:=fun v => R v i) (G:=good t η r' R z s) (D:=gap i.val/t) (Y:=x (i.val+1)/2)
    (y:=fun a => t*z a) (U:=fun a => ∑ v, later (cut t η r' R z s v) ((R v).symm a)) hε hε1
    (by positivity) (by positivity) (fun a => mul_nonneg ht.le (h.cost a)) (fun a => h.cut_load a)
    fun v hv => ⟨?_,?_⟩).trans ?_
  · have h1 := abs_lt.mp ((good_iff v).mp hv i.val (hi.trans_le hrr)).1
    have h2 : costs t R z v i.val = t*z (R v i) := pad_at _ i
    rw [h2] at h1
    linarith
  · obtain ⟨p,hp,h1⟩ := h.name_load hη hηx (hi.trans_le hrr) t2 t3 hv rfl
      (τ:=ε/4*(gap i.val/t)) (by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ ht.le
        have h2 : (r':ℝ)*η ≤ r'*η*3 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r') hη.le]
        have h3 : ε/4*gap r ≤ ε/4*gap i.val := mul_le_mul_of_nonneg_left hgr (by positivity)
        linarith) ht
    rw [hp] at h1
    exact h1
  · have h1 := mul_le_mul_of_nonneg_left hdef
      (show 0 ≤ 2/(gap i.val/t*(x (i.val+1)/2)*ε) by positivity)
    have h2 : 2/(gap i.val/t*(x (i.val+1)/2)*ε)*(n*(e*(V 0+1))/t) =
        4*(V 0+1)/(gap i.val*x (i.val+1)*ε)*(e*n) := by field_simp; ring
    have h3 : 4*(V 0+1)/(gap i.val*x (i.val+1)*ε) ≤ 4*(V 0+1)/(gap r*x (r+1)*ε) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (mul_le_mul hgr hxr hxr0.le hgi.le) hε.le)
    have h4 := mul_le_mul_of_nonneg_right h3 hen
    have h5 := mul_le_mul_of_nonneg_left hmiss (show 0 ≤ 4/ε by positivity)
    rw [add_mul]
    exact add_le_add h5 (h1.trans (h2.le.trans h4))

/-- Good ballots use different names at different positions. -/
theorem Fits.apart (_h : Fits μ R z s) {r : ℕ} (hrr : r ≤ r')
    (hηi : ∀ i < r, 2*η ≤ x (i+1)-x (i+2)) {v v' : Fin n} (hv : v ∈ good t η r' R z s)
    (hv' : v' ∈ good t η r' R z s) {i j : Fin m} (hi : i.val < r) (hj : j.val < r)
    (hij : R v i = R v' j) : i = j := by
  have hcost (v) (i : Fin m) : costs t R z v i.val = t*z (R v i) := pad_at _ i
  have h1 := abs_lt.mp ((good_iff v).mp hv i.val (hi.trans_le hrr)).1
  have h2 := abs_lt.mp ((good_iff v').mp hv' j.val (hj.trans_le hrr)).1
  rw [hcost,hij] at h1
  rw [hcost] at h2
  rcases lt_trichotomy i.val j.val with h3 | h3 | h3
  · have := x_antitone.antitone (show i.val+2 ≤ j.val+1 by omega)
    linarith [hηi i.val hi]
  · exact Fin.ext h3
  · have := x_antitone.antitone (show j.val+2 ≤ i.val+1 by omega)
    linarith [hηi j.val hj]

end

/-- An electorate with cost close to 2√(Cm) has almost only good ballots. -/
theorem most_good {κ η e δ : ℝ} {r' : ℕ} (hκ : 0 < κ) (hclose : ∀ y s : ℕ → ℝ,
      (∀ i, 0 ≤ s i) → (∀ i, 1*s i ≤ y i) → (∀ j, loss 1 j (rest y j) (y j) (s j) < κ) →
        ∀ i < r', |y i-x (i+1)| < η ∧ |s i-x (i+1)/1| < η)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1/2) (hδ2 : 4*δ*V 0 ≤ e*κ) (hn : 0 < n) (hm : 0 < m)
    {R : Fin n → Ballot m} (hR : (1-δ)*(2*√(V 0*m)) ≤ solo R) :
    ∃ z s, Fits (m/(n:ℝ)^2) R z s ∧
      (n:ℝ)-(good (n*√(V 0/m)) η r' R z s).card ≤ e*n := by
  have hC := value_pos
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨ht,hs1,hs2,hs3⟩ := solo_scale hn hm
  set t := (n:ℝ)*√(V 0/m)
  have hroot : 0 < √(V 0*m) := sqrt_pos.mpr (by positivity)
  obtain ⟨z,s,h,hgain⟩ := solo_fits hn hm (R:=R) (F:=(1-2*δ)*(2*√(V 0*m)))
    (mul_nonneg (by linarith) (by positivity)) (lt_of_lt_of_le (by nlinarith) hR)
  refine ⟨z,s,h,?_⟩
  have h1 := h.bad_few (η:=η) ht hclose
  rw [hs1] at h1
  generalize ((good t η r' R z s).card:ℝ) = G at h1 ⊢
  have h2 : κ/t*(n-G) ≤ 4*δ*√(V 0*m) := by linarith
  rw [div_mul_eq_mul_div,div_le_iff₀ ht] at h2
  have h3 : κ*(n-G) ≤ κ*(e*n) := by
    calc _ ≤ 4*δ*√(V 0*m)*t := h2
      _ = 4*δ*(t*√(V 0*m)) := by ring
      _ = 4*δ*V 0*n := by rw [hs2]; ring
      _ ≤ e*κ*n := mul_le_mul_of_nonneg_right hδ2 hn'.le
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 hκ

/-- An electorate with cost close to 2√(Cm) splits into classes of prescribed sizes. -/
theorem rigidity {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (r : ℕ) : ∃ δ > 0, ∀ m n : ℕ, 0 < n → 0 < m →
    ∀ R : Fin n → Ballot m, (1-δ)*(2*√(V 0*m)) ≤ solo R → r ≤ m ∧ ∃ G : Finset (Fin n),
      (1-ε)*n ≤ G.card ∧
      (∀ v ∈ G, ∀ i : Fin m, i.val < r →
        |(count R i (R v i):ℝ)*(gap i.val/(n*√(V 0/m)))-1| ≤ ε) ∧
      ∀ v ∈ G, ∀ v' ∈ G, ∀ i j : Fin m, i.val < r → j.val < r → R v i = R v' j → i = j := by
  classical
  have hC := value_pos
  have hg := gap_pos r
  have hX := x_pos (r+1)
  obtain ⟨K,hK⟩ : ∃ K, K = 4/ε+4*(V 0+1)/(gap r*x (r+1)*ε) := ⟨_,rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨e,he,he1,he2⟩ : ∃ e > 0, e ≤ ε/4*gap r ∧ e*(1+r*K) ≤ ε := by
    refine ⟨min (ε/4*gap r) (ε/(1+r*K)),lt_min (by positivity) (by positivity),min_le_left _ _,?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  obtain ⟨r',hrr,hr'⟩ : ∃ r', r ≤ r' ∧ gap r' < e/2 := by
    obtain ⟨p,hp⟩ := exists_nat_gt (2/e)
    refine ⟨max r p,le_max_left _ _,(gap_small _).trans_lt ?_⟩
    have h2 : (p:ℝ) ≤ (max r p : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
    rw [div_lt_iff₀ he] at hp
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨η,hη,hη1,hηe,hηx,hηi⟩ := tolerances r r' (half_pos he)
  obtain ⟨κ,hκ,hclose⟩ := close_lists one_pos r' hη
  obtain ⟨δ,hδ,hδ1,hδ2⟩ : ∃ δ > 0, δ ≤ 1/2 ∧ 4*δ*V 0 ≤ e*κ := by
    refine ⟨min (1/2) (e*κ/(4*V 0)),lt_min (by positivity) (by positivity),min_le_left _ _,?_⟩
    have := min_le_right (1/2) (e*κ/(4*V 0))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨δ,hδ,fun m n hn hm R hR => ?_⟩
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨ht,-,-,hs3⟩ := solo_scale hn hm
  obtain ⟨z,s,h,hmiss⟩ := most_good (r':=r') hκ hclose hδ hδ1 hδ2 hn hm hR
  set t := (n:ℝ)*√(V 0/m)
  have he3 : e ≤ ε := by
    have : 0 ≤ e*(r*K) := by positivity
    linarith [show e*(1+r*K) = e+e*(r*K) by ring]
  have hGpos : 0 < (good t η r' R z s).card := by
    have h1 : e*n ≤ ε*n := mul_le_mul_of_nonneg_right he3 hn'.le
    have h2 : 0 < (1-ε)*n := mul_pos (by linarith) hn'
    have : (0:ℝ) < (good t η r' R z s).card := by linarith
    exact_mod_cast this
  obtain ⟨v₁,hv₁⟩ := card_pos.mp hGpos
  refine ⟨hrr.trans (good_long hηx hv₁),(good t η r' R z s).filter fun v => ∀ i : Fin m, i.val < r →
    |(count R i (R v i):ℝ)*(gap i.val/t)-1| ≤ ε,?_,fun v hv => (mem_filter.mp hv).2,
    fun v hv v' hv' i j hi hj hij => h.apart hrr (fun i hi => (hηi i hi).2.2) (mem_filter.mp hv).1
      (mem_filter.mp hv').1 hi hj hij⟩
  have h1 := pass_all (G:=good t η r' R z s) (r:=r) (B:=K*(e*n))
    (fun i v => |(count R i (R v i):ℝ)*(gap i.val/t)-1| ≤ ε) (by positivity) fun i hi => by
      rw [hK]
      exact h.wrong_position ht hη hη1 hηx hs3 (by linarith) hmiss hε hε1.le hrr he1 hi (hηi i.val hi)
  have h2 := mul_le_mul_of_nonneg_right he2 hn'.le
  linarith [show e*(1+r*K)*n = e*n+r*(K*(e*n)) by ring]

#print axioms JointRanks.Templates.rigidity
end JointRanks.Templates
