import GapChoice

/-! The design. Region 0 holds the first name of a copy. It shares a cell at
rank 1 with region 1. At each of the ranks 2 to L, region 1 shares a cell with a
fresh side region, and all side regions lie in one cell at rank J, completed by
region 2. Each rank from 2 to L then adds to the answer. -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real JointRanks.Reading JointRanks.Stationary

/-- Size of region 1. -/
def width : ℝ := 1/gap 1 - 1/gap 0

theorem width_pos : 0 < width :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (gap_pos 1) (gap_anti 0))

/-- Answer accumulated over n ranks, counted back from rank L. -/
def climb (L : ℕ) : ℕ → ℝ
  | 0 => 0
  | n+1 => (1-gap (L-n)*width) * (1 + climb L n)

theorem gap_width {i : ℕ} (hi : 1 ≤ i) : 0 ≤ 1 - gap i*width := by
  have ha : gap i ≤ gap 1 := antitone_nat_of_succ_le (fun n => (gap_anti n).le) hi
  have h1 := gap_pos 1
  have h2 : width ≤ 1/gap 1 := by have := gap_pos 0; unfold width; linarith [one_div_pos.mpr this]
  have h3 : gap i*width ≤ gap 1*(1/gap 1) := mul_le_mul ha h2 width_pos.le h1.le
  rw [mul_one_div_cancel h1.ne'] at h3
  linarith

theorem climb_ge (L n : ℕ) (hn : n + 1 ≤ L) :
    n * (1 - ∑ i ∈ Ico (L+1-n) (L+1), gap i*width) ≤ climb L n := by
  induction n with
  | zero => simp [climb]
  | succ n ih =>
    have h := ih (by omega)
    have h1 := gap_width (i:=L-n) (by omega)
    have h2 : 0 ≤ gap (L-n)*width := mul_nonneg (gap_pos _).le width_pos.le
    have h3 : ∑ i ∈ Ico (L+1-(n+1)) (L+1), gap i*width =
        gap (L-n)*width + ∑ i ∈ Ico (L+1-n) (L+1), gap i*width := by
      rw [sum_eq_sum_Ico_succ_bot (by omega)]
      rw [show L+1-(n+1) = L-n by omega,show L-n+1 = L+1-n by omega]
    have h4 : 0 ≤ ∑ i ∈ Ico (L+1-n) (L+1), gap i*width :=
      sum_nonneg fun i _ => mul_nonneg (gap_pos _).le width_pos.le
    rw [climb,h3]
    set s := ∑ i ∈ Ico (L+1-n) (L+1), gap i*width
    set a := gap (L-n)*width
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add_right h 1) h1)
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith [mul_nonneg h2 h4,mul_nonneg hn0 (mul_nonneg h2 h4),mul_nonneg h1 h4]

/-- A lower bound of the order of the number of ranks. -/
theorem climb_linear {L : ℕ} (hL : 2 ≤ L) : ((L:ℝ)-1) * (1 - x 2*width) ≤ climb L (L-1) := by
  have h := climb_ge L (L-1) (by omega)
  rw [show L+1-(L-1) = 2 by omega,Ico_add_one_right_eq_Icc,← sum_mul,Nat.cast_sub (by omega)] at h
  refine le_trans ?_ h
  have h1 := mul_le_mul_of_nonneg_right (gap_sum L) width_pos.le
  have hL' : (2:ℝ) ≤ L := by exact_mod_cast hL
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

section
variable (L J : ℕ)

def level (i : ℕ) : ℝ := -(climb L (L+1-i) * gap J)
def answer (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then width*gap 1*climb L (L-1)*gap J else
    if j = J then gap J else level L J j - level L J (j+1)

abbrev Zone (J : ℕ) := Fin 3 ⊕ Fin (J+1)

def holds (i : ℕ) : Zone J → Bool
  | .inl 0 => decide (i ≤ 1)
  | .inl 1 => decide (1 ≤ i ∧ i ≤ L)
  | .inl 2 => decide (i = J)
  | .inr k => decide (2 ≤ k.val ∧ k.val ≤ L ∧ (i = k.val ∨ i = J))

def area : Zone J → ℝ
  | .inl 0 => 1/gap 0
  | .inl 1 => width
  | .inl 2 => 1/gap J - ∑ i ∈ Icc 2 L, (1/gap i - width)
  | .inr k => if 2 ≤ k.val ∧ k.val ≤ L then 1/gap k.val - width else 0

variable {L J}

theorem zone_sum (F : Zone J → ℝ) : ∑ ω, F ω =
    F (.inl 0) + F (.inl 1) + F (.inl 2) + ∑ k, F (.inr k) := by
  rw [Fintype.sum_sum_type,Fin.sum_univ_three]

theorem side_width {i : ℕ} (hi : 1 ≤ i) : 0 ≤ 1/gap i - width := by
  have h := gap_width hi
  have hg := gap_pos i
  rw [sub_nonneg,le_div_iff₀ hg]
  linarith

theorem level_top {i : ℕ} (hi : L < i) : level L J i = 0 := by
  unfold level
  rw [show L+1-i = 0 by omega]; simp [climb]

theorem level_step {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ L) :
    level L J i = (1-gap i*width) * (level L J (i+1) - gap J) := by
  unfold level
  rw [show L+1-i = (L-i)+1 by omega,climb,show L-(L-i) = i by omega,show L+1-(i+1) = L-i by omega]
  ring

variable (hL : 2 ≤ L) (hJ : L < J)

include hJ in
theorem answer_mid {j : ℕ} (h2 : 2 ≤ j) (hj : j ≤ L) :
    answer L J j = level L J j - level L J (j+1) := by
  unfold answer
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]

theorem answer_top (h0 : 2 ≤ J) : answer L J J = gap J := by
  unfold answer
  rw [if_neg (by omega),if_neg (by omega),if_pos rfl]

def pass (i : ℕ) (ω : Zone J) : ℝ :=
  ∑ j ∈ range (J+1), if i ≤ j then (if holds L J j ω then answer L J j else 0) else 0

include hL hJ in
theorem pass_first {i : ℕ} (hi : i ≤ 1) :
    pass (L:=L) i (.inl 0 : Zone J) = answer L J 1 := by
  unfold pass
  rw [sum_eq_single 1]
  · simp [holds,hi]
  · intro j _ hj
    by_cases h0 : j = 0
    · subst h0; simp [answer]
    · have : ¬ j ≤ 1 := by omega
      simp [holds,this]
  · intro h; simp at h; omega

include hJ in
theorem pass_pair {i : ℕ} (h2 : 2 ≤ i) (hi : i ≤ L) :
    pass (L:=L) i (.inl 1 : Zone J) = level L J i := by
  have h : level L J i = level L J i - level L J (J+1) := by rw [level_top (i:=J+1) (by omega)]; ring
  unfold pass
  rw [h,← Design.telescope (level L J) (by omega : i ≤ J+1)]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i ≤ j
  · rw [if_pos hij,if_pos hij]
    by_cases hj : j ≤ L
    · rw [if_pos (by simp [holds]; omega),answer_mid hJ (by omega) hj]
    · rw [if_neg (by simp [holds]; omega),level_top (i:=j) (by omega),level_top (i:=j+1) (by omega)]
      ring
  · rw [if_neg hij,if_neg hij]

include hL hJ in
theorem pass_pair_one :
    pass (L:=L) 1 (.inl 1 : Zone J) = answer L J 1 + level L J 2 := by
  rw [← pass_pair hJ le_rfl hL]
  unfold pass
  have h : ∑ j ∈ range (J+1), (if j = 1 then answer L J 1 else 0) = answer L J 1 := by
    rw [sum_ite_eq' (range (J+1)) 1,if_pos (mem_range.mpr (by omega))]
  rw [← h,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h1 : j = 1
  · subst h1
    have : 1 ≤ L := by omega
    simp [holds,this]
  · by_cases h2 : 2 ≤ j
    · have : 1 ≤ j := by omega
      simp [h1,h2,this]
    · have : ¬ 1 ≤ j := by omega
      simp [h1,h2,this]

include hL hJ in
theorem pass_side {i : ℕ} {k : Fin (J+1)} (h2 : 2 ≤ k.val) (hk : k.val ≤ L) (hi : i ≤ J) :
    pass (L:=L) i (.inr k : Zone J) = (if i ≤ k.val then answer L J k.val else 0) + gap J := by
  unfold pass
  have h : ∑ j ∈ range (J+1), ((if j = k.val then (if i ≤ k.val then answer L J k.val else 0) else 0) +
      if j = J then gap J else 0) = (if i ≤ k.val then answer L J k.val else 0) + gap J := by
    rw [sum_add_distrib,sum_ite_eq' (range (J+1)) k.val,sum_ite_eq' (range (J+1)) J,
      if_pos (mem_range.mpr k.isLt),if_pos (mem_range.mpr (by omega))]
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  have ht := answer_top (L:=L) (J:=J) (by omega)
  by_cases h1 : j = k.val
  · have h3 : k.val ≠ J := by omega
    rw [h1]
    simp [holds,h2,hk,h3]
  · by_cases h3 : j = J
    · rw [h3]
      have h4 : J ≠ k.val := by omega
      simp [holds,h2,hk,h4,hi,ht]
    · simp [holds,h1,h3]

include hL hJ in
theorem pass_rest : pass (L:=L) J (.inl 2 : Zone J) = gap J := by
  unfold pass
  rw [sum_eq_single J]
  · simpa [holds] using answer_top (L:=L) (J:=J) (by omega)
  · intro j _ hj; simp [holds,hj]
  · intro h; simp at h

include hJ in
theorem side_sum (F : ℕ → ℝ) : ∑ k : Fin (J+1), (if 2 ≤ k.val ∧ k.val ≤ L then F k.val else 0) =
    ∑ i ∈ Icc 2 L, F i := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if 2 ≤ k ∧ k ≤ L then F k else 0) (J+1),← sum_filter]
  refine sum_congr (by ext i; simp; omega) fun _ _ => rfl

/-- The design with answer proportional to L. -/
def ladder (hroom : ∑ i ∈ Icc 2 L, 1/gap i ≤ 1/gap J) : Design J where
  Region := Zone J
  fin := inferInstance
  own := holds L J
  used i := decide (i ≤ L ∨ i = J)
  q := area L J
  ψ := answer L J
  pull := answer L J 1
  q_nonneg := by
    rintro (k | k)
    · fin_cases k
      · exact (one_div_pos.mpr (gap_pos 0)).le
      · exact width_pos.le
      · refine sub_nonneg.mpr ((sum_le_sum fun i _ => ?_).trans hroom)
        linarith [width_pos]
    · change 0 ≤ if 2 ≤ k.val ∧ k.val ≤ L then 1/gap k.val - width else 0
      split
      · rename_i h; exact side_width (by omega)
      · exact le_rfl
  own_used := by
    rintro i (k | k) h
    · fin_cases k <;> simp [holds] at h ⊢ <;> omega
    · simp [holds] at h ⊢; omega
  used_le := by intro i h; simp at h; omega
  ψ_used := by
    intro i h
    simp at h
    unfold answer
    rw [if_neg (by omega),if_neg (by omega),if_neg h.2,level_top (by omega),level_top (by omega)]
    ring
  ψ_zero := by simp [answer]
  used_zero := by simp
  used_last := by simp
  last_pos := by omega
  cell := by
    intro i h
    simp at h
    rw [zone_sum]
    by_cases h0 : i = 0
    · subst h0
      have : (0:ℕ) ≠ J := by omega
      have h3 : ∑ k : Fin (J+1), (if holds L J 0 (.inr k) = true then area L J (.inr k) else 0) = 0 :=
        sum_eq_zero fun k _ => if_neg (by simp [holds]; omega)
      rw [h3]
      simp [holds,area,this]
    · by_cases h1 : i = 1
      · subst h1
        have a1 : (1:ℕ) ≠ J := by omega
        have a2 : 1 ≤ L := by omega
        have h3 : ∑ k : Fin (J+1), (if holds L J 1 (.inr k) = true then area L J (.inr k) else 0) = 0 :=
          sum_eq_zero fun k _ => if_neg (by simp [holds]; omega)
        rw [h3]
        simp [holds,area,a1,a2,width]
      · by_cases h2 : i = J
        · subst h2
          have h3 : ∑ k : Fin (i+1), (if holds L i i (.inr k) = true then area L i (.inr k) else 0) =
              ∑ j ∈ Icc 2 L, (1/gap j - width) := by
            rw [← side_sum hJ]
            refine sum_congr rfl fun k _ => ?_
            by_cases hk : 2 ≤ k.val ∧ k.val ≤ L
            · rw [if_pos (by simp [holds]; omega),if_pos hk]
              simp [area,hk]
            · rw [if_neg (by simp [holds]; omega),if_neg hk]
          rw [h3]
          have a1 : ¬ i ≤ 1 := by omega
          have a2 : ¬ i ≤ L := by omega
          simp [holds,area,a1,a2]
        · have hi : i ≤ L := by omega
          have h3 : ∑ k : Fin (J+1), (if holds L J i (.inr k) = true then area L J (.inr k) else 0) =
              1/gap i - width := by
            rw [sum_eq_single (⟨i,by omega⟩ : Fin (J+1))]
            · have : 2 ≤ i := by omega
              simp [holds,area,hi,this]
            · intro k _ hk
              refine if_neg ?_
              have : k.val ≠ i := fun e => hk (Fin.ext e)
              simp [holds]; omega
            · simp
          rw [h3]
          have a1 : ¬ i ≤ 1 := by omega
          have a2 : 1 ≤ i := by omega
          simp [holds,area,a1,a2,h2,hi]
  own_part := by
    intro i
    change (∑ ω, if holds L J i ω then area L J ω * pass (L:=L) i ω else 0) = _
    rw [zone_sum]
    by_cases h0 : i = 0
    · subst h0
      have a1 : (0:ℕ) ≠ J := by omega
      have h3 : ∑ k : Fin (J+1), (if holds L J 0 (.inr k) = true then area L J (.inr k) *
          pass (L:=L) 0 (.inr k) else 0) = 0 :=
        sum_eq_zero fun k _ => if_neg (by simp [holds]; omega)
      rw [h3,pass_first hL hJ (by omega)]
      simp [holds,area,a1]
      ring
    · by_cases h1 : i = 1
      · subst h1
        have a1 : (1:ℕ) ≠ J := by omega
        have a2 : 1 ≤ L := by omega
        have h3 : ∑ k : Fin (J+1), (if holds L J 1 (.inr k) = true then area L J (.inr k) *
            pass (L:=L) 1 (.inr k) else 0) = 0 :=
          sum_eq_zero fun k _ => if_neg (by simp [holds]; omega)
        rw [h3,pass_first hL hJ le_rfl,pass_pair_one hL hJ]
        have g0 := gap_pos 0
        have g1 := gap_pos 1
        simp [holds,area,a1,a2]
        unfold answer level
        simp only [one_ne_zero,if_false,if_true]
        rw [show L+1-2 = L-1 by omega]
        unfold width
        field_simp
        ring
      · by_cases h2 : i = J
        · subst h2
          have h3 : ∑ k : Fin (i+1), (if holds L i i (.inr k) = true then area L i (.inr k) *
              pass (L:=L) i (.inr k) else 0) = ∑ j ∈ Icc 2 L, (1/gap j - width) * gap i := by
            rw [← side_sum hJ]
            refine sum_congr rfl fun k _ => ?_
            by_cases hk : 2 ≤ k.val ∧ k.val ≤ L
            · rw [if_pos (by simp [holds]; omega),if_pos hk,pass_side hL hJ hk.1 hk.2 le_rfl,
                if_neg (by omega)]
              simp [area,hk]
            · rw [if_neg (by simp [holds]; omega),if_neg hk]
          rw [h3,pass_rest hL hJ,← sum_mul]
          have a1 : ¬ i ≤ 1 := by omega
          have a2 : ¬ i ≤ L := by omega
          have g := gap_pos i
          simp only [holds,area,a1,a2,h0,decide_false,decide_true,and_false,Bool.false_eq_true,
            if_false,if_true]
          field_simp
          ring
        · by_cases hi : i ≤ L
          · have h3 : ∑ k : Fin (J+1), (if holds L J i (.inr k) = true then area L J (.inr k) *
                pass (L:=L) i (.inr k) else 0) = (1/gap i - width)*(answer L J i + gap J) := by
              rw [sum_eq_single (⟨i,by omega⟩ : Fin (J+1))]
              · have a : 2 ≤ i := by omega
                rw [if_pos (by simp [holds]; omega),pass_side hL hJ a hi (by omega),if_pos le_rfl]
                simp [area,hi,a]
              · intro k _ hk
                refine if_neg ?_
                have : k.val ≠ i := fun e => hk (Fin.ext e)
                simp [holds]; omega
              · simp
            rw [h3,pass_pair hJ (by omega) hi,answer_mid hJ (by omega) hi]
            have a1 : ¬ i ≤ 1 := by omega
            have a2 : 1 ≤ i := by omega
            have g := gap_pos i
            have h4 := level_step (J:=J) (by omega : 2 ≤ i) hi
            simp only [holds,area,a1,a2,h0,h2,hi,decide_false,decide_true,and_true,Bool.false_eq_true,
              if_false,if_true,zero_add,add_zero]
            field_simp
            linear_combination h4
          · have h3 : ∑ k : Fin (J+1), (if holds L J i (.inr k) = true then area L J (.inr k) *
                pass (L:=L) i (.inr k) else 0) = 0 :=
              sum_eq_zero fun k _ => if_neg (by simp [holds]; omega)
            rw [h3]
            have a1 : ¬ i ≤ 1 := by omega
            simp [holds,a1,h2,hi,h0]

end

/-- Distortion with at most τ√m draws stays strictly above the limit 2√(Cm). -/
theorem strict_gap {τ : ℝ} (hτ : 0 < τ) : ∃ B, 2*√(V 0) < B ∧
    ∀ᶠ m : ℕ in Filter.atTop, ∀ T (limit : Asked T m → Prop), limit (fun _ => ∅) →
      (T:ℝ) ≤ τ*√m → B*√m ≤ distortion T m limit := by
  have g0 := gap_pos 0
  have g1 := gap_pos 1
  have hw := width_pos
  have hs : 0 < 1 - x 2*width := by have := loss_small; unfold width; linarith
  set c := gap 0*(width*gap 1*(1 - x 2*width)) with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨L,J,hL,hJ,h1,h2⟩ := depth_exists (τ/c)
  refine (ladder hL hJ h2).forces hτ ?_
  have gJ := gap_pos J
  have h3 := climb_linear hL
  change τ * x (J+1) < gap 0 * answer L J 1
  unfold answer
  rw [if_neg one_ne_zero,if_pos rfl]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hc0] at h1
  calc _ < ((L:ℝ)-1)*gap J*c := h1
    _ = gap 0*(width*gap 1*(((L:ℝ)-1)*(1 - x 2*width))*gap J) := by rw [hc]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (by positivity)) gJ.le) g0.le

#print axioms JointRanks.Rankings.ladder
#print axioms JointRanks.Rankings.strict_gap
end JointRanks.Rankings
