import HideNear
import ValueScale

/-! Finitely many lists nearly attain V(Λ) for every Λ away from zero. This gives the lower
bounds 2√(m V(ℓ/(8s²))) for order s. -/
noncomputable section
namespace JointRanks.Hide
open Finset Filter Real JointRanks.Reading
open JointRanks.Rankings (later gain list_score gain_cost)

theorem value_list {L : ℝ} (hL : 0 < L) : ∃ xs, feasible 1 xs ∧ xs.sum < 1 ∧ score L 1 1 xs = V L := by
  obtain ⟨n,hn⟩ := exists_nat_ge (1/(2*L))
  rw [div_le_iff₀ (by positivity)] at hn
  obtain ⟨xs,h1,h2,h3⟩ := witness L 1 n one_pos 1 one_pos
  exact ⟨xs,h1,h2,by rw [h3,finite_value n (by linarith)]; ring⟩

theorem value_family {Λ₀ δ : ℝ} (hΛ : 0 < Λ₀) (hδ : 0 < δ) (hδ1 : δ < 1) : ∃ I : Finset (List ℝ),
    (∀ xs ∈ I, feasible 1 xs ∧ xs.sum < 1) ∧
      ∀ Λ, Λ₀ ≤ Λ → ∃ xs ∈ I, (1-δ)*V Λ ≤ score Λ 1 1 xs := by
  classical
  choose f h1 h2 h3 using fun i : ℕ => value_list (show 0 < Λ₀*(1+δ)^i by positivity)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/Λ₀) (show 1 < 1+δ by linarith)
  refine ⟨insert [] ((range (N+1)).image f),fun xs hxs => ?_,fun Λ hh => ?_⟩
  · rcases mem_insert.mp hxs with rfl | h
    · exact ⟨⟨by simp,by simp⟩,by simp⟩
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨h1 i,h2 i⟩
  · have hV : 0 ≤ V Λ := (value_low.trans (value_mono (hΛ.le.trans hh))).trans' (by norm_num)
    rcases le_or_gt 1 Λ with h | h
    · refine ⟨[],mem_insert_self _ _,?_⟩
      have h4 := value_upper (L:=Λ)
      rw [max_eq_right h] at h4
      have : score Λ 1 1 [] = Λ := by simp [score]
      rw [this]
      nlinarith
    · obtain ⟨i,hi1,hi2⟩ := exists_nat_pow_near (x:=Λ/Λ₀) (y:=1+δ)
        ((one_le_div hΛ).mpr hh) (by linarith)
      rw [le_div_iff₀ hΛ] at hi1
      rw [div_lt_iff₀ hΛ] at hi2
      have hiN : i < N := by
        by_contra hn
        have h4 := pow_le_pow_right₀ (show 1 ≤ 1+δ by linarith) (not_lt.mp hn)
        rw [div_lt_iff₀ hΛ] at hN
        nlinarith
      refine ⟨f i,mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr (by omega))),?_⟩
      have h5 : V Λ ≤ (1+δ)*V (Λ₀*(1+δ)^i) := by
        refine (value_mono ?_).trans (value_scale (by linarith))
        rw [pow_succ] at hi2; linarith
      have h6 : V (Λ₀*(1+δ)^i) ≤ score Λ 1 1 (f i) := by
        rw [← h3 i,score_change (Λ₀*(1+δ)^i) Λ]
        exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _))
      calc _ ≤ (1-δ)*((1+δ)*V (Λ₀*(1+δ)^i)) := by gcongr
        _ = (1-δ^2)*V (Λ₀*(1+δ)^i) := by ring
        _ ≤ 1*V (Λ₀*(1+δ)^i) := by
          refine mul_le_mul_of_nonneg_right (by nlinarith) ?_
          exact (by norm_num : (0:ℝ) ≤ 1/4).trans (value_lower (by positivity))
        _ ≤ _ := by rw [one_mul]; exact h6

/-- The list in the form used for elections. -/
theorem list_worth (xs : List ℝ) (Λ : ℝ) :
    worthOf xs.get ((1-xs.sum)/2) (4*Λ) = score Λ 1 1 xs := by
  have hs : ∑ i, xs.get i = xs.sum := by
    conv_rhs => rw [← List.ofFn_get xs,List.sum_ofFn]
  have h1 := gain_cost xs.get
  have h2 := list_score xs 1 1
  unfold worthOf
  rw [score_change 0 Λ,h2,hs]
  rw [h1]; ring

theorem list_facts {xs : List ℝ} (h : feasible 1 xs) (h1 : xs.sum < 1) :
    (∀ i, 0 ≤ xs.get i) ∧ 0 < (1-xs.sum)/2 ∧ ∑ i, xs.get i+(1-xs.sum)/2 ≤ 1 := by
  have hs : ∑ i, xs.get i = xs.sum := by
    conv_rhs => rw [← List.ofFn_get xs,List.sum_ofFn]
  exact ⟨fun i => h.1 _ (List.get_mem xs i),by linarith,by rw [hs]; linarith⟩

/-- V changes little near zero. -/
theorem value_zero {Λ : ℝ} (h : 0 ≤ Λ) : V Λ ≤ (1+4*Λ)*V 0 := by
  have h1 : V Λ ≤ V 0+Λ := by
    refine csSup_le ⟨_,contains Λ 1⟩ ?_
    rintro _ ⟨xs,ha,rfl⟩
    rw [score_change 0 Λ]
    have h2 := le_csSup (attainable_bounded 0) ⟨xs,ha,rfl⟩
    have h3 : 0 ≤ xs.sum := List.sum_nonneg ha.1
    have h4 : (Λ-0)*(1-xs.sum)^2 ≤ Λ := by
      rw [sub_zero]
      exact mul_le_of_le_one_right h (pow_le_one₀ (by linarith [ha.2]) (by linarith))
    exact add_le_add h2 h4
  nlinarith [value_low]

theorem root_loss {t m a b : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hm : 0 ≤ m) (ha : 0 ≤ a) (h : t*a ≤ b) :
    t*(2*√(m*a)) ≤ 2*√(m*b) := by
  have h1 : t*√(m*a) ≤ √(m*b) := by
    calc _ = √(t^2)*√(m*a) := by rw [sqrt_sq ht]
      _ = √(t^2*(m*a)) := (sqrt_mul (sq_nonneg t) _).symm
      _ ≤ _ := by
        refine sqrt_le_sqrt ?_
        calc _ ≤ t*(m*a) := mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg hm ha)
          _ = m*(t*a) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h hm
  linarith

/-- Small arguments are covered by complete rankings. -/
theorem hard_small {S : ℕ → ℕ → ℕ → ℝ} (hS : Hard S) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ m : ℕ in atTop, ∀ (T d : ℕ) (Λ : ℝ),
    0 ≤ Λ → Λ ≤ ε/8 → (1-ε)*(2*√(m*V Λ)) ≤ S m T d := by
  have hV := value_low
  filter_upwards [hS.full ((1-ε/2)*V 0) (by nlinarith) (by nlinarith)] with m h T d Λ h0 h1
  refine le_trans ?_ (h T d)
  rw [mul_comm ((1-ε/2)*V 0)]
  refine root_loss (by linarith) (by linarith) (Nat.cast_nonneg _)
    ((by norm_num : (0:ℝ) ≤ 1/4).trans (value_lower h0)) ?_
  have h2 := value_zero h0
  calc _ ≤ (1-ε)*((1+4*Λ)*V 0) := mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = ((1-ε)*(1+4*Λ))*V 0 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)

theorem lower_small {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ m : ℕ in atTop, ∀ (T d : ℕ) (Λ : ℝ),
    0 ≤ Λ → Λ ≤ ε/8 → (1-ε)*(2*√(m*V Λ)) ≤ drawCost m T d := hard_small draws_hard hε hε1

theorem list_step {δ ε A S Λ : ℝ} {xs : List ℝ} {m : ℕ} (hδ : 0 < δ) (hδε : 20*δ ≤ ε) (hε1 : ε < 1)
    (hΛ : 0 ≤ Λ) (hA : (1-δ)^3/(1+5*δ) ≤ A) (h : (1-δ)*V Λ ≤ score Λ 1 1 xs)
    (hS : A*(2*√(m*max 0 (score Λ 1 1 xs))) ≤ S) : (1-ε)*(2*√(m*V Λ)) ≤ S := by
  have hV := (by norm_num : (0:ℝ) ≤ 1/4).trans (value_lower hΛ)
  have h1 := root_loss (t:=1-δ) (m:=m) (by linarith) (by linarith) (Nat.cast_nonneg _) hV
    (h.trans (le_max_right 0 _))
  have h2 : 1-ε ≤ (1-δ)^3/(1+5*δ)*(1-δ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have h3 : (1-δ)^3*(1-δ) = 1-4*δ+6*δ^2-4*δ^3+δ^4 := by ring
    have h4 : δ ≤ 1/20 := by linarith
    have h5 : 0 ≤ δ^2*(1-δ) := by have : 0 ≤ 1-δ := by linarith
                                  positivity
    have h6 : (1-ε)*(1+5*δ) ≤ (1-20*δ)*(1+5*δ) := by gcongr
    nlinarith [pow_pos hδ 4]
  have h7 : 0 ≤ (1-δ)^3/(1+5*δ) := by
    have : 0 ≤ 1-δ := by linarith
    positivity
  have h8 : 0 ≤ 2*√(m*V Λ) := by positivity
  calc _ ≤ (1-δ)^3/(1+5*δ)*(1-δ)*(2*√(m*V Λ)) := mul_le_mul_of_nonneg_right h2 h8
    _ = (1-δ)^3/(1+5*δ)*((1-δ)*(2*√(m*V Λ))) := by ring
    _ ≤ (1-δ)^3/(1+5*δ)*(2*√(m*max 0 (score Λ 1 1 xs))) := by gcongr
    _ ≤ A*(2*√(m*max 0 (score Λ 1 1 xs))) := by gcongr
    _ ≤ _ := hS

theorem argument_four (l : ℝ) (s : ℕ) : l/(2*(s:ℝ)^2) = 4*(l/(8*(s:ℝ)^2)) := by
  rcases Nat.eq_zero_or_pos s with rfl | h
  · simp
  · have : (0:ℝ) < s := Nat.cast_pos.mpr h
    field_simp; ring

/-- The lower bound of Theorem 1 for limited draws and for exact tables. -/
theorem hard_lower {S : ℕ → ℕ → ℕ → ℝ} (hS : Hard S) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ m : ℕ in atTop, ∀ T d : ℕ, 0 < d →
    (1-ε)*(2*√(m*V (log m/(8*(d:ℝ)^2)))) ≤ S m T d := by
  obtain ⟨I,hI1,hI2⟩ := value_family (Λ₀:=ε/8) (δ:=ε/20) (by positivity) (by positivity) (by linarith)
  have hE : ∀ᶠ m : ℕ in atTop, ∀ xs ∈ I, ∀ T d : ℕ, 0 < d → 4*(ε/8) ≤ log m/(2*(d:ℝ)^2) →
      (1-ε/20)/(1+5*(ε/20))*(2*√(m*max 0 (worthOf xs.get ((1-xs.sum)/2) (log m/(2*(d:ℝ)^2))))) ≤
        S m T d := by
    refine (eventually_all_finset I).mpr fun xs hxs => ?_
    obtain ⟨h1,h2,h3⟩ := list_facts (hI1 xs hxs).1 (hI1 xs hxs).2
    exact list_exact hS h1 h2 h3 (by positivity) (by positivity) (by linarith)
  filter_upwards [hE,hard_small hS hε hε1] with m hm hs T d hd
  have hΛ : 0 ≤ log m/(8*(d:ℝ)^2) := by have := log_natCast_nonneg m; positivity
  rcases le_total (log m/(8*(d:ℝ)^2)) (ε/8) with h | h
  · exact hs T d _ hΛ h
  · obtain ⟨xs,hxs,hv⟩ := hI2 _ h
    have h1 := hm xs hxs T d hd (by rw [argument_four]; linarith)
    rw [argument_four,list_worth] at h1
    refine list_step (δ:=ε/20) (by positivity) (by linarith) hε1 hΛ ?_ hv h1
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h2 : 0 ≤ 1-ε/20 := by linarith
    calc (1-ε/20)^3 = (1-ε/20)*(1-ε/20)^2 := by ring
      _ ≤ (1-ε/20)*1 := by
        refine mul_le_mul_of_nonneg_left (pow_le_one₀ h2 (by linarith)) h2
      _ = _ := mul_one _

/-- The lower bound for d reads per ballot and any number of ballots. -/
theorem exact_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ m : ℕ in atTop, ∀ T d : ℕ, 0 < d →
    (1-ε)*(2*√(m*V (log m/(8*(d:ℝ)^2)))) ≤ drawCost m T d := hard_lower draws_hard hε hε1

/-- The lower bound for order s = v+2g+2 when the errors are small. -/
theorem near_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m : ℕ in atTop,
    ∀ T d s v g : ℕ, √(m:ℝ) ≤ T → log T ≤ (1/2+ε/320)*log m → (d:ℝ) ≤ log m → 0 < g →
      s = v+(2*g+2) → v+1 < d → d ≤ v*s → leak d s v g*(1+T*s/√(m*log m)) ≤ κ →
      (1-ε)*(2*√(m*V (log m/(8*(s:ℝ)^2)))) ≤ drawCost m T d := by
  obtain ⟨I,hI1,hI2⟩ := value_family (Λ₀:=ε/8) (δ:=ε/20) (by positivity) (by positivity) (by linarith)
  have hne : I.Nonempty := by
    obtain ⟨xs,h,_⟩ := hI2 (ε/8) le_rfl
    exact ⟨xs,h⟩
  have hE : ∀ xs ∈ I, ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ m : ℕ in atTop, ∀ T d s v g : ℕ,
      √(m:ℝ) ≤ T → log T ≤ (1/2+ε/20/16)*log m → 4*(ε/8) ≤ log m/(2*(s:ℝ)^2) → (d:ℝ) ≤ log m →
      0 < g → s = v+(2*g+2) → v+1 < d → d ≤ v*s → leak d s v g*(1+T*s/√(m*log m)) ≤ κ →
      (1-ε/20)^3/(1+5*(ε/20))*
        (2*√(m*max 0 (worthOf xs.get ((1-xs.sum)/2) (log m/(2*(s:ℝ)^2))))) ≤ drawCost m T d := by
    intro xs hxs
    obtain ⟨h1,h2,h3⟩ := list_facts (hI1 xs hxs).1 (hI1 xs hxs).2
    exact list_near h1 h2 h3 (by positivity) (by positivity) (by linarith)
  choose! κ hκ0 hκ using hE
  refine ⟨I.inf' hne κ,(lt_inf'_iff hne).mpr fun xs hxs => hκ0 xs hxs,?_⟩
  filter_upwards [(eventually_all_finset I).mpr hκ,lower_small hε hε1]
    with m hm hs T d s v g hT hT2 hd hg hsv hv hdv herr
  have hΛ : 0 ≤ log m/(8*(s:ℝ)^2) := by have := log_natCast_nonneg m; positivity
  rcases le_total (log m/(8*(s:ℝ)^2)) (ε/8) with h | h
  · exact hs T d _ hΛ h
  · obtain ⟨xs,hxs,hv'⟩ := hI2 _ h
    have h1 := hm xs hxs T d s v g hT (hT2.trans_eq (by ring)) (by rw [argument_four]; linarith) hd hg
      hsv hv hdv (herr.trans (inf'_le κ hxs))
    rw [argument_four,list_worth] at h1
    exact list_step (δ:=ε/20) (by positivity) (by linarith) hε1 hΛ le_rfl hv' h1

#print axioms JointRanks.Hide.exact_lower
#print axioms JointRanks.Hide.near_lower
end JointRanks.Hide
