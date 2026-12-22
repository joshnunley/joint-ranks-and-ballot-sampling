import ListStable
import Obstruction

/-! The limit function stays strictly below 2√(Cμ). A name occurs an integer number of times.
Near equality almost every list is close to the optimal one, so the load of the name at rank
i+1 is close to a multiple of D_{i+1}/t. For some i no multiple equals one, and the unused
capacity costs a fixed amount. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real Filter Topology JointRanks.Reading JointRanks.Rankings JointRanks.Stationary

section
variable {k : ℕ}

/-- A finite list continued by zeros. -/
def pad (f : Fin k → ℝ) (n : ℕ) : ℝ := if h : n < k then f ⟨n,h⟩ else 0

theorem pad_at (f : Fin k → ℝ) (i : Fin k) : pad f i.val = f i := by simp [pad]

theorem pad_out (f : Fin k → ℝ) {n : ℕ} (h : k ≤ n) : pad f n = 0 := by
  simp [pad,not_lt.mpr h]

theorem pad_nonneg {f : Fin k → ℝ} (h : ∀ i, 0 ≤ f i) (n : ℕ) : 0 ≤ pad f n := by
  unfold pad; split
  · exact h _
  · exact le_rfl

theorem pad_le {f g : Fin k → ℝ} {t : ℝ} (h : ∀ i, t*f i ≤ g i) (n : ℕ) : t*pad f n ≤ pad g n := by
  unfold pad; split
  · exact h _
  · simp

theorem gain_pad (f : Fin k → ℝ) : Rankings.gain f = ∑ j ∈ range k, pad f j/((j:ℝ)+1) := by
  rw [sum_range]
  simp only [pad_at]
  rfl

theorem later_pad (f : Fin k → ℝ) (i : Fin k) :
    later f i = ∑ j ∈ range k, if i.val ≤ j then pad f j/((j:ℝ)+1) else 0 := by
  rw [sum_range]
  simp only [pad_at]
  rfl

theorem used_pad (q : Fin k → ℝ) (j : Fin k) :
    1-rest (pad q) (j.val+1) = ∑ i : Fin k, if i ≤ j then q i else 0 := by
  have h1 : ∑ i : Fin k, (if i ≤ j then q i else 0) =
      ∑ i ∈ range k, if i ≤ j.val then pad q i else 0 := by
    rw [sum_range]
    simp only [pad_at]
    rfl
  rw [h1,← sum_filter]
  have h2 : (range k).filter (fun i => i ≤ j.val) = range (j.val+1) := by
    ext i; have := j.isLt; simp only [mem_filter,mem_range]; omega
  rw [h2,rest]
  ring

theorem account (q f : Fin k → ℝ) : ∑ i, q i*later f i =
    ∑ j ∈ range k, pad f j*(1-rest (pad q) (j+1))/((j:ℝ)+1) := by
  rw [sum_range]
  simp only [pad_at,used_pad]
  unfold later
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  split <;> ring

theorem later_mono {f g : Fin k → ℝ} (h : ∀ i, f i ≤ g i) (i : Fin k) : later f i ≤ later g i := by
  unfold later
  refine sum_le_sum fun j _ => ?_
  split
  · exact div_le_div_of_nonneg_right (h j) (by positivity)
  · exact le_rfl

end

section
variable {k N : ℕ} {μ t : ℝ} {P : Fin N → Ballot k} {z : Fin k → ℝ} {s : Fin N → Fin k → ℝ}

/-- The scaled costs along list v. -/
def costs (t : ℝ) (P : Fin N → Ballot k) (z : Fin k → ℝ) (v : Fin N) : ℕ → ℝ :=
  pad fun i => t*z (P v i)

theorem load_sum (t : ℝ) (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ) :
    ∑ a, t*z a*∑ v, later (s v) ((P v).symm a) =
      ∑ v, ∑ j ∈ range k, pad (s v) j*(1-rest (costs t P z v) (j+1))/((j:ℝ)+1) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← Equiv.sum_comp (P v)]
  simp only [Equiv.symm_apply_apply]
  exact account (fun i => t*z (P v i)) (s v)

/-- The loss of one list. -/
def short (t : ℝ) (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ) (v : Fin N) : ℝ :=
  V 0/t-∑ j ∈ range k, pad (s v) j*rest (costs t P z v) (j+1)/((j:ℝ)+1)

theorem gain_split (t : ℝ) (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ) :
    ∑ v, Rankings.gain (s v) = ∑ a, t*z a*∑ v, later (s v) ((P v).symm a)+
      ∑ v, (V 0/t-short t P z s v) := by
  rw [load_sum,← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [short,sub_sub_cancel,← sum_add_distrib,gain_pad]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_div]
  congr 1
  ring

theorem Fits.pad_cost (h : Fits μ P z s) (ht : 0 < t) (v : Fin N) (j : ℕ) :
    t*pad (s v) j ≤ costs t P z v j :=
  pad_le (fun i => mul_le_mul_of_nonneg_left (h.high v i) ht.le) j

theorem Fits.costs_nonneg (h : Fits μ P z s) (ht : 0 < t) (v : Fin N) (j : ℕ) :
    0 ≤ costs t P z v j := pad_nonneg (fun _ => mul_nonneg ht.le (h.cost _)) j

theorem Fits.short_nonneg (h : Fits μ P z s) (ht : 0 < t) (v : Fin N) : 0 ≤ short t P z s v :=
  sub_nonneg.mpr (loss_total ht (pad_nonneg (h.low v)) (h.pad_cost ht v) k)

/-- Unused capacity and the losses of all lists account for the whole distance to the bound. -/
theorem Fits.defect (h : Fits μ P z s) (ht : 0 < t) :
    ∑ a, t*z a*(1-∑ v, later (s v) ((P v).symm a))+∑ v, short t P z s v ≤
      N*(t*μ+V 0/t)-∑ v, Rankings.gain (s v) := by
  rw [gain_split t P z s]
  simp only [mul_sub,mul_one,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_sum]
  have := mul_le_mul_of_nonneg_left h.budget ht.le
  linarith

theorem Fits.gain_upper (h : Fits μ P z s) (ht : 0 < t) :
    ∑ v, Rankings.gain (s v) ≤ N*(t*μ+V 0/t) := by
  have h1 := h.defect ht
  have h2 : 0 ≤ ∑ a, t*z a*(1-∑ v, later (s v) ((P v).symm a)) :=
    sum_nonneg fun a _ => mul_nonneg (mul_nonneg ht.le (h.cost a)) (sub_nonneg.mpr (h.load a))
  have h3 := sum_nonneg fun v (_ : v ∈ univ) => h.short_nonneg ht v
  linarith

end

/-- The multiplier that balances the two terms. -/
theorem balance {μ : ℝ} (hμ : 0 < μ) : ∃ t > 0, t*μ = V 0/t ∧ t*μ+V 0/t = 2*√(V 0*μ) := by
  have hC := value_pos
  have h0 : 0 < √(V 0*μ) := sqrt_pos.mpr (mul_pos hC hμ)
  have h1 := mul_self_sqrt (mul_pos hC hμ).le
  refine ⟨√(V 0*μ)/μ,by positivity,?_,?_⟩
  · rw [div_mul_cancel₀ _ hμ.ne',eq_div_iff (by positivity),mul_div_assoc',h1]
    field_simp
  · have h2 : V 0/(√(V 0*μ)/μ) = √(V 0*μ) := by
      rw [div_div_eq_mul_div,div_eq_iff h0.ne',h1]
    rw [h2,div_mul_cancel₀ _ hμ.ne']
    ring

theorem share_upper {μ : ℝ} (hμ : 0 < μ) : share μ ≤ 2*√(V 0*μ) := by
  obtain ⟨t,ht,_,h2⟩ := balance hμ
  refine csSup_le ⟨_,returns_zero hμ.le⟩ ?_
  rintro _ ⟨k,N,P,z,s,hN,h,rfl⟩
  rw [div_le_iff₀ (Nat.cast_pos.mpr hN),← h2,mul_comm]
  exact h.gain_upper ht

theorem gap_small (n : ℕ) : gap n ≤ 1/((n:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity),mul_comm,← left_gap]
  unfold left
  linarith [sum_nonneg fun j (_ : j ∈ range (n+1)) => (x_pos (j+1)).le]

theorem x_antitone : StrictAnti x := strictAnti_nat_of_succ_lt x_anti

theorem x_le_one (n : ℕ) : x n ≤ 1 := by rw [← x_zero]; exact x_antitone.antitone (Nat.zero_le n)

theorem left_le_one (n : ℕ) : left n ≤ 1 := by
  unfold left
  linarith [sum_nonneg fun j (_ : j ∈ range n) => (x_pos (j+1)).le]

theorem tail_gap {i r : ℕ} (h : i ≤ r) : ∑ j ∈ Ico i r, x (j+1)/((j:ℝ)+1) = gap i-gap r := by
  induction r, h using Nat.le_induction with
  | base => simp
  | succ r h ih => rw [sum_Ico_succ_top h,ih,gap_step]; ring

theorem optimal_sum (r : ℕ) : ∑ j ∈ range r, x (j+1)*left (j+1)/((j:ℝ)+1) =
    V 0-Stationary.rate r*(left r)^2 := by
  induction r with
  | zero => simp [left_zero,value_zero]
  | succ r ih =>
    have h := square_loss r (x (r+1)) (left r)
    rw [div_mul_cancel₀ _ (left_pos r).ne',sub_self,← left_succ] at h
    rw [sum_range_succ,ih]
    linarith

theorem used_sum (r : ℕ) : V 0-gap r ≤ ∑ j ∈ range r, x (j+1)*(1-left (j+1))/((j:ℝ)+1) := by
  have h1 := optimal_sum r
  have h2 := tail_gap (Nat.zero_le r)
  rw [← range_eq_Ico,gap_zero] at h2
  have h3 : ∑ j ∈ range r, x (j+1)*(1-left (j+1))/((j:ℝ)+1) =
      ∑ j ∈ range r, x (j+1)/((j:ℝ)+1)-∑ j ∈ range r, x (j+1)*left (j+1)/((j:ℝ)+1) := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have h4 : 0 ≤ Stationary.rate r*(left r)^2 := by have := rate_pos r; positivity
  rw [h3,h1,h2]
  linarith

section
variable {y s : ℕ → ℝ} {t η : ℝ} {r : ℕ}

theorem tail_near (hη : 0 ≤ η) (h : ∀ j < r, |s j-x (j+1)/t| < η) {i : ℕ} (hi : i ≤ r) :
    |∑ j ∈ Ico i r, s j/((j:ℝ)+1)-(gap i-gap r)/t| ≤ r*η := by
  rw [← tail_gap hi,sum_div,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _j ∈ Ico i r, η := by
        refine sum_le_sum fun j hj => ?_
        have h1 := h j (mem_Ico.mp hj).2
        have h2 : s j/((j:ℝ)+1)-x (j+1)/((j:ℝ)+1)/t = (s j-x (j+1)/t)/((j:ℝ)+1) := by ring
        have h3 : (0:ℝ) < (j:ℝ)+1 := by positivity
        rw [h2,abs_div,abs_of_pos h3,div_le_iff₀ h3]
        nlinarith [Nat.cast_nonneg (α:=ℝ) j]
    _ = ((r-i:ℕ):ℝ)*η := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le r i)) hη

theorem sum_near (ht : 0 < t) (hη : 0 < η) (hη1 : η ≤ 1) (hs : ∀ j, 0 ≤ s j)
    (h : ∀ j < r, |y j-x (j+1)| < η ∧ |s j-x (j+1)/t| < η) :
    (V 0-gap r)/t-r*η*(2+1/t) ≤ ∑ j ∈ range r, s j*(1-rest y (j+1))/((j:ℝ)+1) := by
  have h1 : (V 0-gap r)/t ≤ ∑ j ∈ range r, x (j+1)*(1-left (j+1))/((j:ℝ)+1)/t := by
    rw [← sum_div]; exact div_le_div_of_nonneg_right (used_sum r) ht.le
  have h2 : ∑ _j ∈ range r, η*(2+1/t) = r*η*(2+1/t) := by simp; ring
  rw [← h2]
  refine (sub_le_sub_right h1 _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  have hp : (0:ℝ) < (j:ℝ)+1 := by positivity
  have h3 := abs_lt.mp (h j hj').2
  have h4 : 1-left (j+1)-((j:ℝ)+1)*η ≤ 1-rest y (j+1) := by
    unfold left rest
    rw [sub_sub_cancel,sub_sub_cancel]
    have : ∑ i ∈ range (j+1), x (i+1)-((j:ℝ)+1)*η = ∑ i ∈ range (j+1), (x (i+1)-η) := by
      rw [sum_sub_distrib]; simp
    rw [this]
    refine sum_le_sum fun i hi => ?_
    have := abs_lt.mp (h i (by have := mem_range.mp hi; omega)).1
    linarith
  have h5 := left_pos (j+1)
  have h6 := left_le_one (j+1)
  have h7 := x_le_one (j+1)
  have h8 := x_pos (j+1)
  have h9 : x (j+1)/t ≤ 1/t := div_le_div_of_nonneg_right h7 ht.le
  rw [div_div,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have e1 : (s j*(1-rest y (j+1))/((j:ℝ)+1)+η*(2+1/t))*(((j:ℝ)+1)*t) =
      t*(s j*(1-rest y (j+1))+((j:ℝ)+1)*η*(2+1/t)) := by field_simp
  have e2 : x (j+1)*(1-left (j+1)) = t*(x (j+1)/t*(1-left (j+1))) := by field_simp
  rw [e1,e2]
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  have e3 := mul_le_mul_of_nonneg_left h4 (hs j)
  have e4 : 0 ≤ (s j-x (j+1)/t+η)*(1-left (j+1)) := mul_nonneg (by linarith) (by linarith)
  have e5 : η*(1-left (j+1)) ≤ η := by nlinarith
  have e6 : s j*(((j:ℝ)+1)*η) ≤ (1/t+1)*(((j:ℝ)+1)*η) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e7 : η ≤ ((j:ℝ)+1)*η := by nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  nlinarith

end

/-- If t is no multiple of g, all multiples of g/t stay away from one. -/
theorem multiples_apart {t g : ℝ} (ht : 0 < t) (hg : 0 < g) (h : ∀ n : ℕ, t ≠ n*g) :
    ∃ ρ > 0, ∀ n : ℕ, ρ ≤ |1-n*(g/t)| := by
  set q := ⌊t/g⌋₊
  have h1 : (q:ℝ)*g < t := by
    refine lt_of_le_of_ne ?_ (Ne.symm (h q))
    rw [← le_div_iff₀ hg]; exact Nat.floor_le (by positivity)
  have h2 : t < ((q:ℝ)+1)*g := by rw [← div_lt_iff₀ hg]; exact Nat.lt_floor_add_one _
  have h3 : (q:ℝ)*(g/t) < 1 := by rw [mul_div_assoc',div_lt_one ht]; exact h1
  have h4 : 1 < ((q:ℝ)+1)*(g/t) := by rw [mul_div_assoc',one_lt_div ht]; exact h2
  have h5 : 0 < g/t := by positivity
  refine ⟨min (1-q*(g/t)) (((q:ℝ)+1)*(g/t)-1),lt_min (by linarith) (by linarith),fun n => ?_⟩
  rcases le_or_gt n q with hn | hn
  · have h6 : (n:ℝ)*(g/t) ≤ q*(g/t) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) h5.le
    exact (min_le_left _ _).trans (le_trans (by linarith) (le_abs_self _))
  · have h6 : ((q:ℝ)+1)*(g/t) ≤ n*(g/t) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h5.le
    rw [abs_sub_comm]
    exact (min_le_right _ _).trans (le_trans (by linarith) (le_abs_self _))

section
variable {k N : ℕ} {μ t η : ℝ} {P : Fin N → Ballot k} {z : Fin k → ℝ} {s : Fin N → Fin k → ℝ} {r : ℕ}

/-- The lists that are close to the optimal one on the first r positions. -/
def good (t η : ℝ) (r : ℕ) (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ) :
    Finset (Fin N) := by
  classical
  exact univ.filter fun v => ∀ j < r, |costs t P z v j-x (j+1)| < η ∧ |pad (s v) j-x (j+1)/t| < η

theorem good_iff (v : Fin N) : v ∈ good t η r P z s ↔
    ∀ j < r, |costs t P z v j-x (j+1)| < η ∧ |pad (s v) j-x (j+1)/t| < η := by
  classical
  simp [good]

/-- The first r amounts of the good lists. -/
def cut (t η : ℝ) (r : ℕ) (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ)
    (v : Fin N) (j : Fin k) : ℝ := by
  classical
  exact if v ∈ good t η r P z s ∧ j.val < r then s v j else 0

theorem cut_bad {v : Fin N} (hv : v ∉ good t η r P z s) : cut t η r P z s v = fun _ => 0 := by
  funext j; simp [cut,hv]

theorem cut_pad {v : Fin N} (hv : v ∈ good t η r P z s) (j : ℕ) :
    pad (cut t η r P z s v) j = if j < r then pad (s v) j else 0 := by
  unfold pad cut
  split <;> simp [hv]

theorem Fits.cut_le (h : Fits μ P z s) (v : Fin N) (j : Fin k) : cut t η r P z s v j ≤ s v j := by
  unfold cut; split
  · exact le_rfl
  · exact h.low v j

theorem Fits.cut_low (h : Fits μ P z s) (v : Fin N) (j : Fin k) : 0 ≤ cut t η r P z s v j := by
  unfold cut; split
  · exact h.low v j
  · exact le_rfl

theorem good_long (hη : ∀ j < r, η ≤ x (j+1)/t) {v : Fin N} (hv : v ∈ good t η r P z s) : r ≤ k := by
  by_contra hc
  push Not at hc
  have h1 := ((good_iff v).mp hv k hc).2
  rw [pad_out _ le_rfl,zero_sub,abs_neg] at h1
  exact absurd (h1.trans_le (hη k hc)) (not_lt.mpr (le_abs_self _))

theorem cut_later (hη : ∀ j < r, η ≤ x (j+1)/t) {v : Fin N} (hv : v ∈ good t η r P z s)
    (i : Fin k) : later (cut t η r P z s v) i = ∑ j ∈ Ico i.val r, pad (s v) j/((j:ℝ)+1) := by
  have hr := good_long hη hv
  rw [later_pad,← sum_filter]
  refine (sum_subset (fun j hj => ?_) fun j hj hj' => ?_).symm.trans (sum_congr rfl fun j hj => ?_)
  · have := mem_Ico.mp hj
    simp only [mem_filter,mem_range]; omega
  · rw [cut_pad hv,if_neg,zero_div]
    simp only [mem_filter,mem_range] at hj
    simp only [mem_Ico] at hj'
    omega
  · rw [cut_pad hv,if_pos (mem_Ico.mp hj).2]

theorem Fits.cut_load (h : Fits μ P z s) (a : Fin k) :
    ∑ v, later (cut t η r P z s v) ((P v).symm a) ≤ 1 :=
  (sum_le_sum fun v _ => later_mono (h.cut_le v) _).trans (h.load a)

/-- Few lists are not good when the return is near the bound. -/
theorem Fits.bad_few (h : Fits μ P z s) (ht : 0 < t) {κ : ℝ} (hκ : ∀ y s : ℕ → ℝ,
    (∀ i, 0 ≤ s i) → (∀ i, t*s i ≤ y i) → (∀ j, loss t j (rest y j) (y j) (s j) < κ) →
      ∀ i < r, |y i-x (i+1)| < η ∧ |s i-x (i+1)/t| < η) :
    κ*(N-(good t η r P z s).card) ≤ N*(t*μ+V 0/t)-∑ v, Rankings.gain (s v) := by
  classical
  have h1 := h.defect ht
  have h2 : 0 ≤ ∑ a, t*z a*(1-∑ v, later (s v) ((P v).symm a)) :=
    sum_nonneg fun a _ => mul_nonneg (mul_nonneg ht.le (h.cost a)) (sub_nonneg.mpr (h.load a))
  have h3 (v) (hv : v ∉ good t η r P z s) : κ ≤ short t P z s v := by
    by_contra hc
    push Not at hc
    refine hv ((good_iff v).mpr (hκ _ _ (pad_nonneg (h.low v)) (h.pad_cost ht v) fun j => ?_))
    exact (loss_le ht (pad_nonneg (h.low v)) (h.pad_cost ht v) (fun j => pad_out _) j).trans_lt hc
  have h4 : κ*(N-(good t η r P z s).card) ≤ ∑ v, short t P z s v := by
    have h5 : ((good t η r P z s)ᶜ.card:ℝ) = N-(good t η r P z s).card := by
      rw [card_compl,Fintype.card_fin,Nat.cast_sub (by simpa using card_le_univ (good t η r P z s))]
    calc _ = ∑ _v ∈ (good t η r P z s)ᶜ, κ := by rw [sum_const,nsmul_eq_mul,h5]; ring
      _ ≤ ∑ v ∈ (good t η r P z s)ᶜ, short t P z s v :=
        sum_le_sum fun v hv => h3 v (mem_compl.mp hv)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => h.short_nonneg ht v
  linarith

/-- The capacity left unused by the good lists. -/
theorem Fits.cut_defect (h : Fits μ P z s) (ht : 0 < t) (hη : 0 < η) (hη1 : η ≤ 1)
    (hηx : ∀ j < r, η ≤ x (j+1)/t) :
    ∑ a, t*z a*(1-∑ v, later (cut t η r P z s v) ((P v).symm a)) ≤
      t*(μ*N)-(good t η r P z s).card*((V 0-gap r)/t-r*η*(2+1/t)) := by
  classical
  have h1 : ((good t η r P z s).card:ℝ)*((V 0-gap r)/t-r*η*(2+1/t)) ≤
      ∑ a, t*z a*∑ v, later (cut t η r P z s v) ((P v).symm a) := by
    rw [load_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (good t η r P z s))
      fun v _ hv => ?_)
    · rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ fun v hv => ?_
      refine (sum_near ht hη hη1 (pad_nonneg (h.low v)) ((good_iff v).mp hv)).trans (le_of_eq ?_)
      refine (sum_congr rfl fun j hj => ?_).trans
        (sum_subset (range_mono (good_long hηx hv)) fun j _ hj => ?_)
      · rw [cut_pad hv,if_pos (mem_range.mp hj)]
      · rw [cut_pad hv,if_neg (by simpa using hj),zero_mul,zero_div]
    · rw [cut_bad hv]
      refine (sum_eq_zero fun j _ => ?_).ge
      simp [pad]
  simp only [mul_sub,mul_one,sum_sub_distrib]
  rw [← mul_sum]
  have := mul_le_mul_of_nonneg_left h.budget ht.le
  simp only [mul_sub] at h1
  linarith

/-- The name at a fixed position of a good list has a load near a multiple of D/t. -/
theorem Fits.name_load (_h : Fits μ P z s) (hη : 0 < η) (hηx : ∀ j < r, η ≤ x (j+1)/t)
    {i : Fin k} (hi : i.val < r) (hω1 : 2*η ≤ x i.val-x (i.val+1))
    (hω2 : 2*η ≤ x (i.val+1)-x (i.val+2)) {a : Fin k} {v₀ : Fin N}
    (hv₀ : v₀ ∈ good t η r P z s) (ha : P v₀ i = a) {τ : ℝ} (hτ : gap r/t+r*η ≤ τ) (ht : 0 < t) :
    ∃ n : ℕ, n = ((good t η r P z s).filter fun v => P v i = a).card ∧
      |∑ v, later (cut t η r P z s v) ((P v).symm a)-n*(gap i.val/t)| ≤ n*τ := by
  classical
  have hcost (v) (j : Fin k) : costs t P z v j.val = t*z (P v j) := pad_at _ j
  have hpos (v) (hv : v ∈ good t η r P z s) (hne : P v i ≠ a) :
      later (cut t η r P z s v) ((P v).symm a) = 0 := by
    rw [cut_later hηx hv]
    refine sum_eq_zero fun j hj => absurd hj ?_
    rw [Ico_eq_empty_of_le]
    · simp
    by_contra hc
    push Not at hc
    set j := (P v).symm a with hj
    have h1 := ((good_iff v).mp hv j.val hc).1
    have h2 := ((good_iff v₀).mp hv₀ i.val hi).1
    rw [hcost,hj,Equiv.apply_symm_apply,← hj] at h1
    rw [hcost,ha] at h2
    have h3 : |x (j.val+1)-x (i.val+1)| < 2*η := by
      have := abs_lt.mp h1; have := abs_lt.mp h2
      rw [abs_lt]; constructor <;> linarith
    have h4 : j ≠ i := fun h5 => hne (by rw [← h5,hj,Equiv.apply_symm_apply])
    have h5 := abs_lt.mp h3
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h4) with h6 | h6
    · have := x_antitone.antitone (show j.val+1 ≤ i.val by omega)
      linarith
    · have := x_antitone.antitone (show i.val+2 ≤ j.val+1 by omega)
      linarith
  refine ⟨_,rfl,?_⟩
  have hsum : ∑ v, later (cut t η r P z s v) ((P v).symm a) =
      ∑ v ∈ (good t η r P z s).filter (fun v => P v i = a),
        ∑ j ∈ Ico i.val r, pad (s v) j/((j:ℝ)+1) := by
    refine Eq.trans (sum_subset (subset_univ _) fun v _ hv => ?_).symm (sum_congr rfl fun v hv => ?_)
    · rw [mem_filter] at hv
      by_cases h1 : v ∈ good t η r P z s
      · exact hpos v h1 fun h2 => hv ⟨h1,h2⟩
      · rw [cut_bad h1]; simp [later]
    · obtain ⟨h1,h2⟩ := mem_filter.mp hv
      rw [← h2,Equiv.symm_apply_apply,cut_later hηx h1]
  rw [hsum,← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
  have h1 := tail_near hη.le (fun j hj => ((good_iff v).mp (mem_filter.mp hv).1 j hj).2) hi.le
  have h2 := abs_le.mp h1
  have h3 : 0 < gap r/t := div_pos (gap_pos r) ht
  rw [sub_div] at h2
  rw [abs_le]
  constructor <;> linarith

end

theorem tolerance {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) (i r : ℕ) : ∃ η > 0, η ≤ 1 ∧ 2*η ≤ x (i+1) ∧ 2*η ≤ x i-x (i+1) ∧
      2*η ≤ x (i+1)-x (i+2) ∧ (∀ j < r, η ≤ x (j+1)/t) ∧ r*η*(2+1/t) ≤ τ/2 := by
  have hX := x_pos (i+1)
  have a1 := x_anti i
  have a2 := x_anti (i+1)
  have a3 := x_pos (r+1)
  refine ⟨min (min (min 1 (x (i+1)/2)) (min ((x i-x (i+1))/2) ((x (i+1)-x (i+2))/2)))
    (min (x (r+1)/t) (τ/(2*((r:ℝ)+1)*(2+1/t)))),?_,?_,?_,?_,?_,fun j hj => ?_,?_⟩
  · refine lt_min (lt_min (lt_min one_pos (by positivity)) (lt_min (by linarith) (by linarith)))
      (lt_min (by positivity) (by positivity))
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  · have := (min_le_left (min (min 1 (x (i+1)/2)) (min ((x i-x (i+1))/2) ((x (i+1)-x (i+2))/2)))
      (min (x (r+1)/t) (τ/(2*((r:ℝ)+1)*(2+1/t))))).trans
        ((min_le_left _ _).trans (min_le_right _ _))
    linarith
  · have := (min_le_left (min (min 1 (x (i+1)/2)) (min ((x i-x (i+1))/2) ((x (i+1)-x (i+2))/2)))
      (min (x (r+1)/t) (τ/(2*((r:ℝ)+1)*(2+1/t))))).trans
        ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  · have := (min_le_left (min (min 1 (x (i+1)/2)) (min ((x i-x (i+1))/2) ((x (i+1)-x (i+2))/2)))
      (min (x (r+1)/t) (τ/(2*((r:ℝ)+1)*(2+1/t))))).trans
        ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  · refine ((min_le_right _ _).trans (min_le_left _ _)).trans ?_
    exact div_le_div_of_nonneg_right (x_antitone.antitone (by omega)) ht.le
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg r)) (by positivity)).trans ?_
    have e : (r:ℝ)*(τ/(2*((r:ℝ)+1)*(2+1/t)))*(2+1/t) = (r:ℝ)/((r:ℝ)+1)*(τ/2) := by
      field_simp
    rw [e]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith


/-- Such a name leaves part of its capacity unused, and it occurs a bounded number of times. -/
theorem Fits.name_cost {k N : ℕ} {μ t η : ℝ} {P : Fin N → Ballot k} {z : Fin k → ℝ}
    {s : Fin N → Fin k → ℝ} {r : ℕ} (h : Fits μ P z s) (ht : 0 < t) (hη : 0 < η) {i : Fin k}
    (hη2 : 2*η ≤ x (i.val+1)) (hηx : ∀ j < r, η ≤ x (j+1)/t) (hi : i.val < r)
    (hω1 : 2*η ≤ x i.val-x (i.val+1)) (hω2 : 2*η ≤ x (i.val+1)-x (i.val+2)) {a : Fin k}
    {v₀ : Fin N} (hv₀ : v₀ ∈ good t η r P z s) (ha : P v₀ i = a) {τ ρ M : ℝ}
    (hτ : gap r/t+r*η ≤ τ) (hτ0 : 0 < τ) (hτ1 : τ ≤ gap i.val/(2*t)) (hτ2 : τ ≤ ρ/(2*M))
    (hMd : M = 2*t/gap i.val) (hρ : 0 < ρ) (hρn : ∀ n : ℕ, ρ ≤ |1-n*(gap i.val/t)|) :
    (((good t η r P z s).filter fun v => P v i = a).card:ℝ) ≤ M ∧
      x (i.val+1)*ρ/4 ≤ t*z a*(1-∑ v, later (cut t η r P z s v) ((P v).symm a)) := by
  have hg := gap_pos i.val
  have hX := x_pos (i.val+1)
  have hM : 0 < M := by rw [hMd]; positivity
  obtain ⟨n,hn,hload⟩ := h.name_load hη hηx hi hω1 hω2 hv₀ ha hτ ht
  rw [← hn]
  have hU1 := h.cut_load (t:=t) (η:=η) (r:=r) a
  generalize ∑ v, later (cut t η r P z s v) ((P v).symm a) = U at hload hU1 ⊢
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have b1 := abs_le.mp hload
  have b2 : (n:ℝ)*τ ≤ n*(gap i.val/(2*t)) := mul_le_mul_of_nonneg_left hτ1 hn0
  have b3 : (n:ℝ)*(gap i.val/t) = 2*(n*(gap i.val/(2*t))) := by field_simp
  have b4 : (n:ℝ)*(gap i.val/(2*t)) ≤ 1 := by linarith
  have b5 : (n:ℝ) ≤ M := by
    rw [hMd,le_div_iff₀ hg]
    rw [mul_div_assoc',div_le_one (by positivity)] at b4
    exact b4
  refine ⟨b5,?_⟩
  have c1 : (n:ℝ)*τ ≤ ρ/2 := by
    calc _ ≤ M*(ρ/(2*M)) := mul_le_mul b5 hτ2 hτ0.le hM.le
      _ = _ := by field_simp
  have c2 : ρ/2 ≤ 1-U := by
    have c3 := hρn n
    rcases le_total 0 (1-(n:ℝ)*(gap i.val/t)) with c4 | c4
    · rw [abs_of_nonneg c4] at c3; linarith
    · rw [abs_of_nonpos c4] at c3; linarith
  have c5 : x (i.val+1)/2 ≤ t*z a := by
    have c6 := abs_lt.mp ((good_iff v₀).mp hv₀ i.val hi).1
    have c7 : costs t P z v₀ i.val = t*z (P v₀ i) := pad_at _ i
    rw [c7,ha] at c6
    linarith
  calc x (i.val+1)*ρ/4 = x (i.val+1)/2*(ρ/2) := by ring
    _ ≤ _ := mul_le_mul c5 c2 (by positivity) (by linarith)

theorem final_count {N G κ δ A c B : ℝ} (hN : 0 < N) (hκ : 0 < κ) (hA : 0 < A) (hc : 0 ≤ c)
    (hG : G ≤ N) (h1 : κ*(N-G) ≤ N*δ) (h2 : δ*c ≤ κ*(A/4)) (hB : B ≤ c) (h3 : c-B ≤ A/2) :
    N*c-G*B < N*A := by
  have e2 : (N-G)*B ≤ (N-G)*c := mul_le_mul_of_nonneg_left hB (by linarith)
  have e3 : (N-G)*c ≤ N*(A/4) := by
    refine le_of_mul_le_mul_left (a:=κ) ?_ hκ
    calc κ*((N-G)*c) = κ*(N-G)*c := by ring
      _ ≤ N*δ*c := mul_le_mul_of_nonneg_right h1 hc
      _ = N*(δ*c) := by ring
      _ ≤ N*(κ*(A/4)) := mul_le_mul_of_nonneg_left h2 hN.le
      _ = _ := by ring
  have e5 : N*(c-B) ≤ N*(A/2) := mul_le_mul_of_nonneg_left h3 hN.le
  have e6 : 0 < N*A := by positivity
  linarith [show N*c-G*B = N*(c-B)+(N-G)*B by ring]

/-- The limit function is below the full-information curve at every finite ratio. -/
theorem share_lt {μ : ℝ} (hμ : 0 < μ) : share μ < 2*√(V 0*μ) := by
  classical
  refine (share_upper hμ).lt_of_ne fun heq => ?_
  obtain ⟨t,ht,ht1,ht2⟩ := balance hμ
  have hC := value_pos
  obtain ⟨i,hi⟩ := not_integral ht gap_linear
  have hg := gap_pos i
  obtain ⟨ρ,hρ,hρn⟩ := multiples_apart ht hg hi
  have hX := x_pos (i+1)
  obtain ⟨M,hMd⟩ : ∃ M, M = 2*t/gap i := ⟨_,rfl⟩
  have hM : 0 < M := by rw [hMd]; positivity
  obtain ⟨A,hAd⟩ : ∃ A, A = x (i+1)*ρ/(8*M) := ⟨_,rfl⟩
  have hA : 0 < A := by rw [hAd]; positivity
  obtain ⟨τ,hτ,hτ1,hτ2,hτ3⟩ : ∃ τ > 0, τ ≤ gap i/(2*t) ∧ τ ≤ ρ/(2*M) ∧ τ ≤ A/2 :=
    ⟨min (min (gap i/(2*t)) (ρ/(2*M))) (A/2),lt_min (lt_min (by positivity) (by positivity))
      (by positivity),(min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),min_le_right _ _⟩
  obtain ⟨r,hir,hr⟩ : ∃ r, i < r ∧ gap r/t < τ/2 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (2/(t*τ))
    refine ⟨max (i+1) n,by omega,?_⟩
    have h1 := gap_small (max (i+1) n)
    have h2 : (n:ℝ) ≤ (max (i+1) n : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
    have h3 : 1/(((max (i+1) n : ℕ):ℝ)+1) < t*τ/2 := by
      rw [div_lt_iff₀ (by positivity)] at hn ⊢
      nlinarith [mul_pos ht hτ]
    rw [div_lt_iff₀ ht]
    linarith
  obtain ⟨η,hη,hη1,hη2,hη3,hη4,hη5,hη6⟩ := tolerance ht hτ i r
  obtain ⟨κ,hκ,hclose⟩ := close_lists ht r hη
  obtain ⟨δ,hδ,hδ1,hδ2⟩ : ∃ δ > 0, δ ≤ κ/2 ∧ δ*(V 0/t) ≤ κ*(A/4) := by
    refine ⟨min (κ/2) (κ*(A/4)/(V 0/t)),lt_min (by positivity) (by positivity),min_le_left _ _,?_⟩
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  obtain ⟨_,⟨k,N,P,z,s,hN,h,rfl⟩,hnear⟩ := exists_lt_of_lt_csSup (s:=returns μ)
    ⟨_,returns_zero hμ.le⟩ (show share μ-δ < sSup (returns μ) from sub_lt_self _ hδ)
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  rw [lt_div_iff₀ hN',heq,← ht2] at hnear
  have hbad := h.bad_few (η:=η) ht hclose
  set G := good t η r P z s with hG
  have hGN : (G.card:ℝ) ≤ N := by exact_mod_cast (card_le_univ G).trans (by simp)
  have hbad' : κ*(N-G.card) ≤ N*δ := by nlinarith
  have hhalf : (N:ℝ)/2 ≤ G.card := by
    by_contra hc
    push Not at hc
    have : κ*(N/2) < κ*(N-G.card) := mul_lt_mul_of_pos_left (by linarith) hκ
    nlinarith
  have hGpos : 0 < G.card := by
    have : (0:ℝ) < G.card := by linarith
    exact_mod_cast this
  obtain ⟨v₁,hv₁⟩ := card_pos.mp hGpos
  have hik : i < k := hir.trans_le (good_long hη5 hv₁)
  let i' : Fin k := ⟨i,hik⟩
  have hdef := h.cut_defect ht hη hη1 hη5
  rw [← hG] at hdef
  let U (a : Fin k) : ℝ := ∑ v, later (cut t η r P z s v) ((P v).symm a)
  have hU (a) : U a ≤ 1 := h.cut_load a
  have hrη : (r:ℝ)*η ≤ τ/2 := by
    refine le_trans ?_ hη6
    have : 0 < 1/t := by positivity
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) hη.le]
  let I := G.image fun v => P v i'
  have hname (a) (ha : a ∈ I) : ((G.filter fun v => P v i' = a).card:ℝ) ≤ M ∧
      x (i+1)*ρ/4 ≤ t*z a*(1-U a) := by
    obtain ⟨v₀,hv₀,hva⟩ := mem_image.mp ha
    exact h.name_cost ht hη hη2 hη5 hir hη3 hη4 hv₀ hva (by linarith) hτ hτ1 hτ2 hMd hρ hρn
  have hcount : (G.card:ℝ) ≤ M*I.card := by
    rw [card_eq_sum_card_image (fun v => P v i') G]
    push_cast
    calc _ ≤ ∑ _a ∈ I, M := sum_le_sum fun a ha => (hname a ha).1
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  have hlow : (I.card:ℝ)*(x (i+1)*ρ/4) ≤ ∑ a, t*z a*(1-U a) := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ fun a ha => (hname a ha).2).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ =>
        mul_nonneg (mul_nonneg ht.le (h.cost a)) (sub_nonneg.mpr (hU a)))
  have hlow2 : (N:ℝ)*A ≤ I.card*(x (i+1)*ρ/4) := by
    have d1 : (N:ℝ)/2 ≤ M*I.card := hhalf.trans hcount
    have d2 : (N:ℝ)*A = N/2/M*(x (i+1)*ρ/4) := by rw [hAd]; field_simp; ring
    rw [d2]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ hM]; linarith
  have hB : (V 0-gap r)/t-r*η*(2+1/t) ≤ V 0/t := by
    rw [sub_div]
    have : 0 < gap r/t := div_pos (gap_pos r) ht
    have : 0 ≤ (r:ℝ)*η*(2+1/t) := by positivity
    linarith
  have hgapB : V 0/t-((V 0-gap r)/t-r*η*(2+1/t)) ≤ A/2 := by rw [sub_div]; linarith
  have hhigh := final_count hN' hκ hA (by positivity) hGN hbad' hδ2 hB hgapB
  rw [← ht1] at hhigh
  linarith [hlow2.trans (hlow.trans hdef)]

#print axioms share_upper
#print axioms share_lt
end JointRanks.Templates
