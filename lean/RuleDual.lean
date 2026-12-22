import SizedCost
import Mathlib.Analysis.LocallyConvex.Separation

/-! When does one lottery serve a finite family of electorates? It is enough to bound the
weighted gains of all rivals when every weighted column of utility is at most one. -/
noncomputable section
namespace JointRanks.Reading
open Finset
variable {m n : ℕ}

/-- A nonnegative multiple of a utility that agrees with the ballot. -/
structure Scaled (B : Ballot m) (z : ℝ) (w : Fin m → ℝ) : Prop where
  low : ∀ c, 0 ≤ w c
  sum : ∑ c, w c = z
  anti : ∀ i j : Fin m, i ≤ j → w (B j) ≤ w (B i)

theorem Scaled.zero (B : Ballot m) : Scaled B 0 fun _ => 0 := ⟨fun _ => le_rfl,by simp,fun _ _ _ => le_rfl⟩

theorem Scaled.nonneg {B : Ballot m} {z : ℝ} {w : Fin m → ℝ} (h : Scaled B z w) : 0 ≤ z := by
  rw [← h.sum]; exact sum_nonneg fun c _ => h.low c

theorem Scaled.mix {B : Ballot m} {z z' a b : ℝ} {w w' : Fin m → ℝ} (h : Scaled B z w)
    (h' : Scaled B z' w') (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Scaled B (a*z+b*z') fun c => a*w c+b*w' c := by
  refine ⟨fun c => ?_,?_,fun i j hij => ?_⟩
  · have := h.low c; have := h'.low c; positivity
  · rw [sum_add_distrib,← mul_sum,← mul_sum,h.sum,h'.sum]
  · have h1 := h.anti i j hij; have h2 := h'.anti i j hij
    gcongr

variable {Θ : Type} [Fintype Θ]

/-- The weighted utilities of one assignment. -/
def Charges (P : Θ → Fin n → Ballot m) (z : Θ → Fin m → ℝ)
    (w : Θ → Fin m → Fin n → Fin m → ℝ) : Prop := ∀ θ a v, Scaled (P θ v) (z θ a) (w θ a v)

/-- Weighted total of a column. -/
def column (w : Θ → Fin m → Fin n → Fin m → ℝ) (c : Fin m) : ℝ := ∑ θ, ∑ a, ∑ v, w θ a v c
/-- Weighted total of the rivals' own utilities. -/
def own (w : Θ → Fin m → Fin n → Fin m → ℝ) : ℝ := ∑ θ, ∑ a, ∑ v, w θ a v a

theorem column_mix (w w' : Θ → Fin m → Fin n → Fin m → ℝ) (a b : ℝ) (c : Fin m) :
    column (fun θ i v c => a*w θ i v c+b*w' θ i v c) c = a*column w c+b*column w' c := by
  simp only [column,sum_add_distrib,mul_sum]

theorem own_mix (w w' : Θ → Fin m → Fin n → Fin m → ℝ) (a b : ℝ) :
    own (fun θ i v c => a*w θ i v c+b*w' θ i v c) = a*own w+b*own w' := by
  simp only [own,sum_add_distrib,mul_sum]

theorem rule_exists [Nonempty Θ] (hm : 0 < m) {P : Θ → Fin n → Ballot m} {F : ℝ} (_hF : 0 ≤ F)
    (h : ∀ z w, Charges P z w → (∀ c, column w c ≤ 1) → own w ≤ F) :
    ∃ q : Fin m → ℝ, lottery q ∧ ∀ θ, ∀ u : Fin n → Fin m → ℝ, (∀ v, agrees (P θ v) (u v)) →
      ∀ a, ∑ v, u v a ≤ F * ∑ c, q c * ∑ v, u v c := by
  classical
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  let S : Set (Fin m → ℝ) := {g | ∀ c, g c < 0}
  let C : Set (Fin m → ℝ) := {g | ∃ z w, Charges P z w ∧ g = fun c => F*column w c-own w}
  have hS1 : Convex ℝ S := by
    intro x hx y hy a b ha hb hab c
    have h1 := hx c; have h2 := hy c
    change a*x c+b*y c < 0
    rcases ha.eq_or_lt with h3 | h3
    · have : b = 1 := by linarith
      rw [← h3,this]; linarith
    · nlinarith [mul_neg_of_pos_of_neg h3 h1,mul_nonpos_of_nonneg_of_nonpos hb h2.le]
  have hS2 : IsOpen S := by
    have : S = ⋂ c, {g : Fin m → ℝ | g c < 0} := by ext g; simp [S]
    rw [this]
    exact isOpen_iInter_of_finite fun c => isOpen_lt (continuous_apply c) continuous_const
  have hC : Convex ℝ C := by
    rintro _ ⟨z,w,h1,rfl⟩ _ ⟨z',w',h2,rfl⟩ a b ha hb _
    refine ⟨fun θ i => a*z θ i+b*z' θ i,fun θ i v c => a*w θ i v c+b*w' θ i v c,
      fun θ i v => (h1 θ i v).mix (h2 θ i v) ha hb,funext fun c => ?_⟩
    rw [column_mix,own_mix]
    change a*(F*column w c-own w)+b*(F*column w' c-own w') = _
    ring
  have hdis : Disjoint S C := by
    rw [Set.disjoint_left]
    rintro _ hg ⟨z,w,h1,rfl⟩
    obtain ⟨c₀,_,hc₀⟩ := exists_max_image univ (column w) univ_nonempty
    have hcol (c) : 0 ≤ column w c :=
      sum_nonneg fun θ _ => sum_nonneg fun a _ => sum_nonneg fun v _ => (h1 θ a v).low c
    have hg0 : F*column w c₀-own w < 0 := hg c₀
    have hown : own w ≤ ∑ c, column w c := by
      have h2 : ∑ c, column w c = ∑ θ, ∑ a, ∑ v, ∑ c, w θ a v c := by
        unfold column
        rw [sum_comm]
        refine sum_congr rfl fun θ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_comm]
      rw [h2]
      exact sum_le_sum fun θ _ => sum_le_sum fun a _ => sum_le_sum fun v _ =>
        single_le_sum (fun c _ => (h1 θ a v).low c) (mem_univ a)
    rcases (hcol c₀).eq_or_lt with h0 | h0
    · have h2 : ∑ c, column w c = 0 := sum_eq_zero fun c _ =>
        le_antisymm ((hc₀ c (mem_univ c)).trans h0.ge) (hcol c)
      rw [← h0] at hg0; linarith
    · set M := column w c₀
      have h3 := h (fun θ a => 1/M*z θ a+0*z θ a) (fun θ i v c => 1/M*w θ i v c+0*w θ i v c)
        (fun θ i v => (h1 θ i v).mix (h1 θ i v) (by positivity) le_rfl) (fun c => by
          rw [column_mix,zero_mul,add_zero,one_div_mul_eq_div,div_le_one h0]
          exact hc₀ c (mem_univ c))
      rw [own_mix,zero_mul,add_zero,one_div_mul_eq_div,div_le_iff₀ h0] at h3
      linarith
  obtain ⟨f,t,h1,h2⟩ := geometric_hahn_banach_open hS1 hS2 hC hdis
  let p (c : Fin m) : ℝ := f (Pi.single c 1)
  have hf (g : Fin m → ℝ) : f g = ∑ c, g c*p c := by
    conv_lhs => rw [← Finset.univ_sum_single g]
    rw [map_sum]
    refine sum_congr rfl fun c _ => ?_
    have h3 : (Pi.single c (g c) : Fin m → ℝ) = g c • Pi.single c 1 := by
      rw [← Pi.single_smul,smul_eq_mul,mul_one]
    rw [h3,map_smul,smul_eq_mul]
  have hneg (K : ℝ) (hK : 0 ≤ K) (ε : ℝ) (hε : 0 < ε) (c : Fin m) : -(K*p c)-ε*∑ c, p c < t := by
    have h3 := h1 (fun c' => -(K*if c' = c then 1 else 0)-ε) fun c' => by
      have : 0 ≤ K*(if c' = c then (1:ℝ) else 0) := by split <;> simp [hK]
      linarith
    rw [hf] at h3
    refine lt_of_eq_of_lt ?_ h3
    have h4 (c') : (-(K*if c' = c then (1:ℝ) else 0)-ε)*p c' =
        -(if c' = c then K*p c' else 0)-ε*p c' := by split <;> ring
    simp only [h4]
    rw [sum_sub_distrib,sum_neg_distrib,sum_ite_eq' univ c,if_pos (mem_univ c),mul_sum]
  have ht : 0 ≤ t := by
    by_contra hc
    push Not at hc
    obtain ⟨c⟩ := (inferInstance : Nonempty (Fin m))
    have h3 := hneg 0 le_rfl
    have h4 := h3 (-t/(2*(|∑ c, p c|+1))) (by
      have : 0 < |∑ c, p c|+1 := by positivity
      have : 0 < -t := by linarith
      positivity) c
    have h5 : -t/(2*(|∑ c, p c|+1))*∑ c, p c ≤ -t/2 := by
      have h6 : 0 < |∑ c, p c|+1 := by positivity
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [le_abs_self (∑ c, p c)]
    linarith
  have hp (c) : 0 ≤ p c := by
    by_contra hc
    push Not at hc
    have h3 := hneg ((t+|∑ c, p c|+1)/(-p c)) (by
      have : 0 < -p c := by linarith
      positivity) 1 one_pos c
    have h4 : (t+|∑ c, p c|+1)/(-p c)*p c = -(t+|∑ c, p c|+1) := by
      rw [div_mul_eq_mul_div,div_eq_iff (by linarith)]; ring
    rw [h4] at h3
    linarith [le_abs_self (∑ c, p c)]
  have hsum : 0 < ∑ c, p c := by
    refine (sum_nonneg fun c _ => hp c).lt_of_ne fun h0 => ?_
    have h3 := (sum_eq_zero_iff_of_nonneg fun c _ => hp c).mp h0.symm
    have h4 (g) : f g = 0 := by
      rw [hf]; exact sum_eq_zero fun c _ => by rw [h3 c (mem_univ c),mul_zero]
    have h5 := h1 (fun _ => -1) fun _ => by norm_num
    have h6 := h2 (fun c => F*column (fun (_:Θ) (_:Fin m) (_:Fin n) (_:Fin m) => (0:ℝ)) c-
      own fun (_:Θ) (_:Fin m) (_:Fin n) (_:Fin m) => (0:ℝ)) ⟨fun _ _ => 0,_,fun _ _ _ => Scaled.zero _,rfl⟩
    rw [h4] at h5 h6
    linarith
  refine ⟨fun c => p c/∑ c, p c,⟨fun c => div_nonneg (hp c) hsum.le,by
    rw [← sum_div,div_self hsum.ne']⟩,fun θ₀ u hu a₀ => ?_⟩
  let w : Θ → Fin m → Fin n → Fin m → ℝ := fun θ a v c => if θ = θ₀ ∧ a = a₀ then u v c else 0
  have hw : Charges P (fun θ a => if θ = θ₀ ∧ a = a₀ then 1 else 0) w := by
    intro θ a v
    by_cases h3 : θ = θ₀ ∧ a = a₀
    · obtain ⟨rfl,rfl⟩ := h3
      simp only [w,and_self,if_true]
      exact ⟨(hu v).1,(hu v).2.1,(hu v).2.2⟩
    · simp only [w,if_neg h3]
      exact Scaled.zero _
  have h3 (g : Fin m → Fin m) : ∑ θ, ∑ a, ∑ v, w θ a v (g a) = ∑ v, u v (g a₀) := by
    rw [sum_eq_single θ₀ (fun θ _ hθ => ?_) (by simp),sum_eq_single a₀ (fun a _ ha => ?_) (by simp)]
    · simp [w]
    · exact sum_eq_zero fun v _ => by simp [w,ha]
    · exact sum_eq_zero fun a _ => sum_eq_zero fun v _ => by simp [w,hθ]
  have h4 := ht.trans (h2 _ ⟨_,w,hw,rfl⟩)
  rw [hf] at h4
  have h5 (c) : column w c = ∑ v, u v c := h3 fun _ => c
  have h6 : own w = ∑ v, u v a₀ := h3 fun a => a
  simp only [h5,h6,sub_mul] at h4
  rw [sum_sub_distrib,← mul_sum] at h4
  have h7 : F*∑ c, p c/(∑ c, p c)*∑ v, u v c = (∑ c, F*(∑ v, u v c)*p c)/∑ c, p c := by
    rw [mul_sum,sum_div]
    exact sum_congr rfl fun c _ => by ring
  rw [h7,le_div_iff₀ hsum]
  linarith

#print axioms JointRanks.Reading.rule_exists
end JointRanks.Reading
