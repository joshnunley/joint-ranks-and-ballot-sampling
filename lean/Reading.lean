import SampleCompare

/-! Reading positions on independently drawn ballots.

A `Tree` is a deterministic reading procedure. Each question names one of
the draws and one position, and the next question may depend on every answer
so far. A leaf carries a lottery over the candidates. A `Rule` is a finite
random choice of trees. The restriction to finitely many random seeds loses
nothing, since there are finitely many question patterns up to repeated
questions and leaf lotteries can be averaged. Requests are recorded as sets,
so repeating a question on the same draw is free. -/
noncomputable section
namespace JointRanks.Reading
open Finset

/-- Harmonic numbers. -/
def H (h : ℕ) : ℝ := ∑ i ∈ range h, 1/((i:ℝ)+1)

theorem H_mono {h h' : ℕ} (hh : h ≤ h') : H h ≤ H h' :=
  sum_le_sum_of_subset_of_nonneg (range_mono hh) fun _ _ _ => by positivity

abbrev Ballot (m : ℕ) := Equiv.Perm (Fin m)
abbrev Asked (T m : ℕ) := Fin T → Finset (Fin m)

inductive Tree (T m : ℕ) where
  | stop (q : Fin m → ℝ)
  | ask (j : Fin T) (r : Fin m) (next : Fin m → Tree T m)

variable {T m : ℕ}

def lottery (q : Fin m → ℝ) : Prop := (∀ c, 0 ≤ q c) ∧ ∑ c, q c = 1

namespace Tree

/-- The procedure asks the questions in the list, whatever the answers are. -/
def fixed : Tree T m → List (Fin T × Fin m) → Prop
  | stop _, l => l = []
  | ask j r t, l => ∃ l', l = (j,r) :: l' ∧ ∀ c, (t c).fixed l'

def run (x : Fin T → Ballot m) : Tree T m → Fin m → ℝ
  | stop q => q
  | ask j r t => (t (x j r)).run x

def legal (limit : Asked T m → Prop) : Tree T m → Asked T m → Prop
  | stop q, S => limit S ∧ lottery q
  | ask j r t, S => ∀ c, (t c).legal limit (Function.update S j (insert r (S j)))

theorem run_lottery {limit : Asked T m → Prop} (t : Tree T m) (S : Asked T m)
    (h : t.legal limit S) (x : Fin T → Ballot m) : lottery (t.run x) := by
  induction t generalizing S with
  | stop q => exact h.2
  | ask j r t ih => exact ih _ _ (h _)

theorem legal_mono {l l' : Asked T m → Prop} (hl : ∀ S, l S → l' S) (t : Tree T m)
    (S : Asked T m) (h : t.legal l S) : t.legal l' S := by
  induction t generalizing S with
  | stop q => exact ⟨hl _ h.1,h.2⟩
  | ask j r t ih => exact fun c => ih c _ (h c)

end Tree

structure Rule (T m : ℕ) (limit : Asked T m → Prop) where
  Seed : Type
  finite : Fintype Seed
  weight : Seed → ℝ
  nonneg : ∀ s, 0 ≤ weight s
  total : ∑ s, weight s = 1
  tree : Seed → Tree T m
  legal : ∀ s, (tree s).legal limit (fun _ => ∅)

attribute [instance] Rule.finite

variable {limit : Asked T m → Prop}

namespace Rule

def output (r : Rule T m limit) (x : Fin T → Ballot m) (c : Fin m) : ℝ :=
  ∑ s, r.weight s * (r.tree s).run x c

theorem output_lottery (r : Rule T m limit) (x : Fin T → Ballot m) : lottery (r.output x) := by
  have h (s) := (r.tree s).run_lottery _ (r.legal s) x
  refine ⟨fun c => sum_nonneg fun s _ => mul_nonneg (r.nonneg s) ((h s).1 c),?_⟩
  unfold output
  rw [sum_comm]
  simp only [← mul_sum,(h _).2,mul_one,r.total]

end Rule

/-- All questions are chosen before the first answer. They may depend on the random seed. -/
def Rule.Early (r : Rule T m limit) : Prop := ∀ s, ∃ l, (r.tree s).fixed l

/-- Mean over T independent draws from a finite law. -/
def sampled {Ω : Type} [Fintype Ω] (p : Ω → ℝ) (f : (Fin T → Ω) → ℝ) : ℝ :=
  ∑ x, (∏ j, p (x j)) * f x

/-- Mean utility of each candidate on a finite electorate. -/
def welfare {n : ℕ} (u : Fin n → Fin m → ℝ) (c : Fin m) : ℝ := (∑ i, u i c) / n

/-- Expected welfare over independent uniform draws of voters, the random seed
of the rule and the final lottery. -/
def earned {n : ℕ} (r : Rule T m limit) (P : Fin n → Ballot m) (u : Fin n → Fin m → ℝ) : ℝ :=
  sampled (fun _ : Fin n => (1:ℝ)/n) fun x => ∑ c, r.output (P ∘ x) c * welfare u c

/-- The ratio guarantee on every electorate with n voters. -/
def guarantees (n : ℕ) (r : Rule T m limit) (F : ℝ) : Prop :=
  ∀ P : Fin n → Ballot m, ∀ u : Fin n → Fin m → ℝ, (∀ i, agrees (P i) (u i)) →
    ∀ a, welfare u a ≤ F * earned r P u

/-- Factors that some rule attains when it knows the number of voters. -/
def factors (T m : ℕ) (limit : Asked T m → Prop) : Set ℝ :=
  {F | 0 ≤ F ∧ ∀ n : ℕ, 0 < n → ∃ r : Rule T m limit, guarantees n r F}

def distortion (T m : ℕ) (limit : Asked T m → Prop) : ℝ := sInf (factors T m limit)

/-- Factors attained by rules that choose all questions before the first answer. -/
def earlyFactors (T m : ℕ) (limit : Asked T m → Prop) : Set ℝ :=
  {F | 0 ≤ F ∧ ∀ n : ℕ, 0 < n → ∃ r : Rule T m limit, r.Early ∧ guarantees n r F}

def preset (T m : ℕ) (limit : Asked T m → Prop) : ℝ := sInf (earlyFactors T m limit)

def perDraw (d : ℕ) (S : Asked T m) : Prop := ∀ j, (S j).card ≤ d
def altogether (N : ℕ) (S : Asked T m) : Prop := ∑ j, (S j).card ≤ N

/-- T draws with at most d positions on each. -/
def drawCost (m T d : ℕ) : ℝ := distortion T m (perDraw d)
/-- T draws with at most d positions on each, all chosen in advance. -/
def earlyDraw (m T d : ℕ) : ℝ := preset T m (perDraw d)
/-- N reads altogether, all chosen in advance. -/
def earlyRead (m N : ℕ) : ℝ := preset N m (altogether N)
/-- T complete draws. -/
def sampleCost (m T : ℕ) : ℝ := drawCost m T m
/-- N reads altogether, spread over any draws. At most N draws are ever used. -/
def readCost (m N : ℕ) : ℝ := distortion N m (altogether N)

section laws
variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

theorem sampled_add (f g : (Fin T → Ω) → ℝ) :
    sampled p (fun x => f x + g x) = sampled p f + sampled p g := by
  simp only [sampled,mul_add,sum_add_distrib]

theorem sampled_mul (a : ℝ) (f : (Fin T → Ω) → ℝ) :
    sampled p (fun x => a * f x) = a * sampled p f := by
  simp only [sampled,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem sampled_sum {I : Type} (s : Finset I) (f : I → (Fin T → Ω) → ℝ) :
    sampled p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, sampled p (f i) := by
  simp only [sampled,mul_sum]
  exact sum_comm

theorem sampled_one (hs : ∑ ω, p ω = 1) : sampled (T:=T) p (fun _ => 1) = 1 := by
  simp only [sampled,mul_one]
  rw [← Fintype.prod_sum fun (_ : Fin T) ω => p ω]
  simp [hs]

theorem sampled_const (hs : ∑ ω, p ω = 1) (a : ℝ) : sampled (T:=T) p (fun _ => a) = a := by
  simpa [sampled_one hs] using sampled_mul (T:=T) (p:=p) a (fun _ => 1)

theorem sampled_mono (hp : ∀ ω, 0 ≤ p ω) {f g : (Fin T → Ω) → ℝ} (h : ∀ x, f x ≤ g x) :
    sampled p f ≤ sampled p g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg fun _ _ => hp _)

theorem sampled_nonneg (hp : ∀ ω, 0 ≤ p ω) {f : (Fin T → Ω) → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ sampled p f :=
  sum_nonneg fun x _ => mul_nonneg (prod_nonneg fun _ _ => hp _) (h x)

/-- Independence of a function that is a product over the draws. -/
theorem sampled_prod (g : Fin T → Ω → ℝ) :
    sampled p (fun x => ∏ j, g j (x j)) = ∏ j, ∑ ω, p ω * g j ω := by
  simp only [sampled,← prod_mul_distrib]
  exact (Fintype.prod_sum fun (j : Fin T) ω => p ω * g j ω).symm

/-- The mean of a function of a single draw. -/
theorem sampled_one_draw (hs : ∑ ω, p ω = 1) (j : Fin T) (g : Ω → ℝ) :
    sampled p (fun x => g (x j)) = ∑ ω, p ω * g ω := by
  classical
  have h := sampled_prod (p:=p) (fun i ω => if i = j then g ω else 1)
  have hl (x : Fin T → Ω) : (∏ i, if i = j then g (x i) else 1) = g (x j) := by
    rw [prod_ite_eq' univ j fun i => g (x i)]
    simp
  simp only [hl] at h
  rw [h,prod_eq_single j]
  · simp
  · intro i _ hi
    simp [hi,hs]
  · simp

theorem sampled_two_draws (hs : ∑ ω, p ω = 1) {i j : Fin T} (hij : i ≠ j) (g k : Ω → ℝ) :
    sampled p (fun x => g (x i) * k (x j)) = (∑ ω, p ω * g ω) * ∑ ω, p ω * k ω := by
  classical
  have h := sampled_prod (p:=p) (fun l ω => (if l = i then g ω else 1) * if l = j then k ω else 1)
  have hl (x : Fin T → Ω) : (∏ l, (if l = i then g (x l) else 1) *
      if l = j then k (x l) else 1) = g (x i) * k (x j) := by
    rw [prod_mul_distrib,prod_ite_eq' univ i fun l => g (x l),
      prod_ite_eq' univ j fun l => k (x l)]
    simp
  simp only [hl] at h
  rw [h,← prod_subset (subset_univ {i,j})]
  · rw [prod_pair hij]
    simp [hij,hij.symm]
  · intro l _ hl'
    simp only [mem_insert,mem_singleton,not_or] at hl'
    simp [hl'.1,hl'.2,hs]

end laws

theorem uniform_total {n : ℕ} (hn : 0 < n) : ∑ _i : Fin n, (1:ℝ)/n = 1 := by
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem welfare_eq {n : ℕ} (u : Fin n → Fin m → ℝ) (c : Fin m) :
    welfare u c = avg (fun _ : Fin n => (1:ℝ)/n) u c := by
  unfold welfare avg
  rw [← mul_sum]
  ring

theorem welfare_total {n : ℕ} (hn : 0 < n) {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) : ∑ c, welfare u c = 1 := by
  unfold welfare
  rw [← sum_div,sum_comm]
  simp only [fun i => (hu i).2.1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  field_simp

theorem welfare_nonneg {n : ℕ} {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) (c : Fin m) : 0 ≤ welfare u c :=
  div_nonneg (sum_nonneg fun i _ => (hu i).1 c) (Nat.cast_nonneg n)

theorem factors_below (T m : ℕ) (limit : Asked T m → Prop) : BddBelow (factors T m limit) :=
  ⟨0,fun _ h => h.1⟩

theorem distortion_le {F : ℝ} (hF : 0 ≤ F)
    (h : ∀ n : ℕ, 0 < n → ∃ r : Rule T m limit, guarantees n r F) : distortion T m limit ≤ F :=
  csInf_le (factors_below T m limit) ⟨hF,h⟩

theorem early_factors (T m : ℕ) (limit : Asked T m → Prop) :
    earlyFactors T m limit ⊆ factors T m limit := fun _ hF =>
  ⟨hF.1,fun n hn => (hF.2 n hn).imp fun _ h => h.2⟩

theorem early_below (T m : ℕ) (limit : Asked T m → Prop) : BddBelow (earlyFactors T m limit) :=
  ⟨0,fun _ h => h.1⟩

theorem early_le {F : ℝ} (hF : 0 ≤ F)
    (h : ∀ n : ℕ, 0 < n → ∃ r : Rule T m limit, r.Early ∧ guarantees n r F) : preset T m limit ≤ F :=
  csInf_le (early_below T m limit) ⟨hF,h⟩

def Rule.relax {limit' : Asked T m → Prop} (hl : ∀ S, limit S → limit' S)
    (r : Rule T m limit) : Rule T m limit' where
  Seed := r.Seed
  finite := r.finite
  weight := r.weight
  nonneg := r.nonneg
  total := r.total
  tree := r.tree
  legal s := (r.tree s).legal_mono hl _ (r.legal s)

theorem factors_mono {limit' : Asked T m → Prop} (hl : ∀ S, limit S → limit' S) :
    factors T m limit ⊆ factors T m limit' := fun _ h =>
  ⟨h.1,fun n hn => (h.2 n hn).imp' (Rule.relax hl) fun _ hr => hr⟩

/-- Uniform choice always guarantees the factor m. -/
theorem uniform_early (hm : 0 < m) (h0 : limit fun _ => ∅) : (m:ℝ) ∈ earlyFactors T m limit := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨hp.le,fun n hn => ⟨{
    Seed := Unit
    finite := inferInstance
    weight := fun _ => 1
    nonneg := fun _ => zero_le_one
    total := by simp
    tree := fun _ => .stop fun _ => 1/m
    legal := fun _ => ⟨h0,fun _ => by positivity,by simp [hp.ne']⟩ },fun _ => ⟨[],rfl⟩,?_⟩⟩
  intro P u hu a
  have hw := welfare_total hn hu
  unfold earned Rule.output
  simp only [Fintype.sum_unique,one_mul,Tree.run,← mul_sum,hw,mul_one]
  rw [sampled_const (uniform_total hn),mul_one_div_cancel hp.ne',← hw]
  exact single_le_sum (fun c _ => welfare_nonneg hu c) (mem_univ a)

theorem uniform_factor (hm : 0 < m) (h0 : limit fun _ => ∅) : (m:ℝ) ∈ factors T m limit :=
  early_factors T m limit (uniform_early hm h0)

/-- Choosing the questions in advance never helps. -/
theorem distortion_early (hm : 0 < m) (h0 : limit fun _ => ∅) :
    distortion T m limit ≤ preset T m limit :=
  csInf_le_csInf (factors_below T m limit) ⟨_,uniform_early hm h0⟩ (early_factors T m limit)

theorem draw_early (hm : 0 < m) {d : ℕ} : drawCost m T d ≤ earlyDraw m T d :=
  distortion_early hm fun _ => by simp

theorem read_early (hm : 0 < m) {N : ℕ} : readCost m N ≤ earlyRead m N :=
  distortion_early hm (by simp [altogether])

theorem early_field (hm : 0 < m) (h0 : limit fun _ => ∅) : preset T m limit ≤ m :=
  csInf_le (early_below T m limit) (uniform_early hm h0)

theorem early_mono {limit' : Asked T m → Prop} (hm : 0 < m) (h0 : limit fun _ => ∅)
    (hl : ∀ S, limit S → limit' S) : preset T m limit' ≤ preset T m limit :=
  csInf_le_csInf (early_below T m limit') ⟨_,uniform_early hm h0⟩ fun _ h =>
    ⟨h.1,fun n hn => (h.2 n hn).imp' (Rule.relax hl) fun _ hr => hr⟩

/-- A lower bound for the optimum follows from one bad electorate size. -/
theorem le_distortion (hm : 0 < m) (h0 : limit fun _ => ∅) {F : ℝ} {n : ℕ} (hn : 0 < n)
    (h : ∀ r : Rule T m limit, ∀ G, 0 ≤ G → guarantees n r G → F ≤ G) :
    F ≤ distortion T m limit :=
  le_csInf ⟨_,uniform_factor hm h0⟩ fun G hG =>
    let ⟨r,hr⟩ := hG.2 n hn
    h r G hG.1 hr

theorem distortion_mono {limit' : Asked T m → Prop} (hm : 0 < m) (h0 : limit fun _ => ∅)
    (hl : ∀ S, limit S → limit' S) : distortion T m limit' ≤ distortion T m limit :=
  csInf_le_csInf (factors_below T m limit') ⟨_,uniform_factor hm h0⟩ (factors_mono hl)

#print axioms JointRanks.Reading.sampled_prod
#print axioms JointRanks.Reading.uniform_factor
#print axioms JointRanks.Reading.le_distortion
end JointRanks.Reading
