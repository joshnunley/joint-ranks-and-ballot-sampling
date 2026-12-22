import LawBound
import CoinMean

/-! Elections made of many copies of one design. Every copy has one name for
itself at each of the first r ranks, and one hidden bit. Setting the bit adds a
little ballot mass, so a rule that sees few ballots cannot make the matching
name much less likely. -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real JointRanks.Reading
variable {r G : ℕ} {Ω : Type} [Fintype Ω] {own : Fin r → Ω → Bool} {ℓ : Fin r → ℕ}

abbrev sizes (G : ℕ) (ℓ : Fin r → ℕ) (i : Fin r) : ℕ := G + ℓ i
/-- A region of the design, a copy, and a leftover name for every rank. -/
abbrev Atom (Ω : Type) (G : ℕ) (ℓ : Fin r → ℕ) := Ω × Fin G × (∀ i, Fin (ℓ i))

def member (own : Fin r → Ω → Bool) (v : Atom Ω G ℓ) : Voter (sizes G ℓ) := fun i =>
  if own i v.1 then Fin.castAdd (ℓ i) v.2.1 else Fin.natAdd G (v.2.2 i)

variable (p : Bool → Ω → ℝ) (X : Bool → Fin r → ℝ) (Y : Fin r → ℝ)

/-- Rival weights: X for the name of a copy, by its bit, and Y for leftover names. -/
def rivals (ξ : Fin G → Bool) (a : Σ i, Fin (sizes G ℓ i)) : ℝ :=
  Fin.addCases (fun g => X (ξ g) a.1) (fun _ => Y a.1) a.2

def path (own : Fin r → Ω → Bool) (b : Bool) (i : ℕ) (ω : Ω) : ℝ :=
  ∑ j : Fin r, if i ≤ j.val then (if own j ω then X b j else Y j)/((j.val:ℝ)+1) else 0

def mass (b : Bool) : ℝ := ∑ ω, p b ω
def scale (ξ : Fin G → Bool) : ℝ := mean (mass p) ξ
def law (ξ : Fin G → Bool) (v : Atom Ω G ℓ) : ℝ :=
  p (ξ v.2.1) v.1/(G * Fintype.card (∀ i, Fin (ℓ i)))/scale p ξ

variable {p X Y}

omit [Fintype Ω] in
theorem along_member (ξ : Fin G → Bool) (i : ℕ) (v : Atom Ω G ℓ) :
    along (rivals X Y ξ) i (member own v) = path X Y own (ξ v.2.1) i v.1 := by
  unfold along path rivals member
  refine sum_congr rfl fun j _ => ?_
  split
  · congr 1
    dsimp only
    split <;> simp
  · rfl

theorem rivals_nonneg (hX : ∀ b i, 0 ≤ X b i) (hY : ∀ i, 0 ≤ Y i) (ξ : Fin G → Bool)
    (a : Σ i, Fin (sizes G ℓ i)) : 0 ≤ rivals X Y ξ a := by
  obtain ⟨i,c⟩ := a
  refine Fin.addCases (fun g => ?_) (fun a => ?_) c
  · simpa [rivals] using hX _ _
  · simpa [rivals] using hY _

omit [Fintype Ω] in
theorem path_nonneg (hX : ∀ b i, 0 ≤ X b i) (hY : ∀ i, 0 ≤ Y i) (b : Bool) (i : ℕ) (ω : Ω) :
    0 ≤ path X Y own b i ω := by
  refine sum_nonneg fun j _ => ?_
  split
  · refine div_nonneg ?_ (by positivity)
    split; exacts [hX _ _,hY _]
  · exact le_rfl

theorem rivals_total (hG : 0 < G) (ξ : Fin G → Bool) :
    ∑ a : Σ i, Fin (sizes G ℓ i), rivals X Y ξ a =
      G * mean (fun b => ∑ i, X b i) ξ + ∑ i, ℓ i * Y i := by
  have hG' : (G:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
  rw [Fintype.sum_sigma]
  have h (i : Fin r) : ∑ c : Fin (sizes G ℓ i), rivals X Y ξ ⟨i,c⟩ =
      ∑ g, X (ξ g) i + ℓ i * Y i := by
    rw [Fin.sum_univ_add]
    simp [rivals]
  simp only [h,sum_add_distrib]
  rw [sum_comm,mean]
  field_simp

section law
variable (hG : 0 < G) (hℓ : ∀ i, 0 < ℓ i)

include hG in
theorem scale_split (ξ : Fin G → Bool) : ∑ g, ∑ ω, p (ξ g) ω = G * scale p ξ := by
  have hG' : (G:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
  unfold scale mean mass
  field_simp

/-- Sums over the law factor through the leftover names. -/
theorem law_sum (ξ : Fin G → Bool) (F : Ω → Fin G → ℝ) (K : (∀ i, Fin (ℓ i)) → ℝ) :
    ∑ v : Atom Ω G ℓ, law p ξ v * (F v.1 v.2.1 * K v.2.2) =
      (∑ g, ∑ ω, p (ξ g) ω * F ω g)/(G * scale p ξ) *
        ((∑ a, K a)/Fintype.card (∀ i, Fin (ℓ i))) := by
  simp only [law,Fintype.sum_prod_type]
  rw [sum_comm (s:=univ (α:=Fin G)),sum_div,sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_div,sum_mul]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  ring

include hℓ in
theorem card_pos' : (0:ℝ) < Fintype.card (∀ i, Fin (ℓ i)) := by
  have : ∀ i, Nonempty (Fin (ℓ i)) := fun i => ⟨⟨0,hℓ i⟩⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

include hℓ in
theorem law_plain (ξ : Fin G → Bool) (F : Ω → Fin G → ℝ) :
    ∑ v : Atom Ω G ℓ, law p ξ v * F v.1 v.2.1 =
      (∑ g, ∑ ω, p (ξ g) ω * F ω g)/(G * scale p ξ) := by
  have h := law_sum (p:=p) (ℓ:=ℓ) ξ F fun _ => 1
  simp only [mul_one,sum_const,card_univ,nsmul_eq_mul] at h
  rw [h,div_self (card_pos' hℓ).ne',mul_one]

include hℓ in
theorem law_left (ξ : Fin G → Bool) (F : Ω → Fin G → ℝ) (i : Fin r) (c : Fin (ℓ i)) :
    ∑ v : Atom Ω G ℓ, law p ξ v * (if v.2.2 i = c then F v.1 v.2.1 else 0) =
      (∑ g, ∑ ω, p (ξ g) ω * F ω g)/(G * scale p ξ)/ℓ i := by
  classical
  have h := law_sum (p:=p) (ℓ:=ℓ) ξ F fun a => if a i = c then 1 else 0
  simp only [mul_ite,mul_one,mul_zero] at h ⊢
  rw [h,div_eq_mul_one_div _ (ℓ i:ℝ)]
  congr 1
  have hi : (0:ℝ) < ℓ i := Nat.cast_pos.mpr (hℓ i)
  have hN := card_pos' hℓ
  rw [div_eq_div_iff hN.ne' hi.ne',one_mul,sum_boole]
  have h6 : (univ.filter fun a : ∀ i, Fin (ℓ i) => a i = c) =
      Fintype.piFinset fun j => if h : j = i then {h ▸ c} else univ := by
    ext a
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro h j
      by_cases hj : j = i
      · subst hj; simp [h]
      · simp [hj]
    · intro h
      simpa using h i
  rw [h6,Fintype.card_piFinset,Fintype.card_pi]
  rw [← mul_prod_erase univ (fun j => Fintype.card (Fin (ℓ j))) (mem_univ i),
    ← mul_prod_erase univ _ (mem_univ i)]
  rw [dif_pos rfl,card_singleton,one_mul,Fintype.card_fin]
  rw [prod_congr rfl fun j hj => by rw [dif_neg (mem_erase.mp hj).1,card_univ]]
  push_cast; ring

include hG hℓ in
theorem law_total {ξ : Fin G → Bool} (hZ : 0 < scale p ξ) :
    ∑ v : Atom Ω G ℓ, law p ξ v = 1 := by
  have hG' : (0:ℝ) < G := Nat.cast_pos.mpr hG
  have h := law_plain (p:=p) hℓ ξ fun _ _ => 1
  simp only [mul_one] at h
  rw [h,scale_split hG,div_self (by positivity)]

theorem law_nonneg (hp : ∀ b ω, 0 ≤ p b ω) {ξ : Fin G → Bool} (hZ : 0 < scale p ξ)
    (v : Atom Ω G ℓ) : 0 ≤ law p ξ v :=
  div_nonneg (div_nonneg (hp _ _) (by positivity)) hZ.le

include hG in
theorem scale_ge (hm : ∀ ω, p false ω ≤ p true ω) (h1 : 1 ≤ mass p false) (ξ : Fin G → Bool) :
    1 ≤ scale p ξ := by
  have hG' : (0:ℝ) < G := Nat.cast_pos.mpr hG
  have h2 : mass p false ≤ mass p true := sum_le_sum fun ω _ => hm ω
  unfold scale mean
  rw [le_div_iff₀ hG',one_mul]
  calc (G:ℝ) = ∑ _g : Fin G, (1:ℝ) := by simp
    _ ≤ _ := sum_le_sum fun g _ => by cases ξ g <;> linarith

theorem scale_flip {ξ : Fin G → Bool} {g : Fin G} (hg : ξ g = false) :
    scale p (Function.update ξ g true) = scale p ξ + (mass p true - mass p false)/G := by
  unfold scale mean
  rw [← add_div]
  congr 1
  rw [← add_sum_erase _ _ (mem_univ g),← add_sum_erase univ (fun g => mass p (ξ g)) (mem_univ g)]
  rw [Function.update_self,hg,sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (mem_erase.mp hj).1]]
  ring

include hG in
theorem law_flip (hp : ∀ b ω, 0 ≤ p b ω) (hm : ∀ ω, p false ω ≤ p true ω) (h1 : 1 ≤ mass p false)
    {ξ : Fin G → Bool} {g : Fin G} (hg : ξ g = false) (v : Atom Ω G ℓ) :
    (1 - (mass p true - mass p false)/G) * law p ξ v ≤ law p (Function.update ξ g true) v := by
  have hG' : (0:ℝ) < G := Nat.cast_pos.mpr hG
  have hZ := scale_ge hG hm h1 ξ
  have h2 : mass p false ≤ mass p true := sum_le_sum fun ω _ => hm ω
  have hc : 0 ≤ (mass p true - mass p false)/G := div_nonneg (by linarith) hG'.le
  have hf := scale_flip (p:=p) hg
  set c := (mass p true - mass p false)/G
  set z := scale p ξ
  have h3 : p (ξ v.2.1) v.1 ≤ p (Function.update ξ g true v.2.1) v.1 := by
    by_cases h : v.2.1 = g
    · rw [h,Function.update_self,hg]; exact hm _
    · rw [Function.update_of_ne h]
  unfold law
  rw [hf]
  set a := p (ξ v.2.1) v.1/(G * Fintype.card (∀ i, Fin (ℓ i))) with ha
  have ha0 : 0 ≤ a := div_nonneg (hp _ _) (by positivity)
  have h4 : a ≤ p (Function.update ξ g true v.2.1) v.1/(G * Fintype.card (∀ i, Fin (ℓ i))) :=
    div_le_div_of_nonneg_right h3 (by positivity)
  refine le_trans ?_ (div_le_div_of_nonneg_right h4 (by linarith))
  rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
  have h5 : (1-c)*(z+c) ≤ z := by nlinarith
  calc (1-c)*a*(z+c) = a*((1-c)*(z+c)) := by ring
    _ ≤ a*z := mul_le_mul_of_nonneg_left h5 ha0

end law

#print axioms JointRanks.Rankings.law_sum
#print axioms JointRanks.Rankings.law_left
#print axioms JointRanks.Rankings.law_flip
end JointRanks.Rankings
