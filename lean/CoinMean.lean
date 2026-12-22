import Reading
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Fair independent bits. The mean of a function of one bit over G bits is
close to its expectation, with an error of order 1/√G on average. -/
noncomputable section
namespace JointRanks.Rankings
open Finset Real JointRanks.Reading
variable {G : ℕ}

/-- Expectation over G fair bits. -/
def coins (F : (Fin G → Bool) → ℝ) : ℝ := sampled (T:=G) (fun _ : Bool => (1:ℝ)/2) F

def mean (φ : Bool → ℝ) (ξ : Fin G → Bool) : ℝ := (∑ g, φ (ξ g))/G
def mix (φ : Bool → ℝ) : ℝ := (φ false + φ true)/2
def sign (b : Bool) : ℝ := if b then 1 else -1
/-- Imbalance of the bits. -/
def sway (ξ : Fin G → Bool) : ℝ := |∑ g, sign (ξ g)|/G

theorem coin_total : ∑ _b : Bool, (1:ℝ)/2 = 1 := by simp

theorem coins_mono {F F' : (Fin G → Bool) → ℝ} (h : ∀ ξ, F ξ ≤ F' ξ) : coins F ≤ coins F' :=
  sampled_mono (fun _ => by positivity) h

theorem mean_split (φ : Bool → ℝ) (hG : 0 < G) (ξ : Fin G → Bool) :
    mean φ ξ = mix φ + (∑ g, sign (ξ g))/G * ((φ true - φ false)/2) := by
  have hG' : (G:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG.ne'
  have h (b : Bool) : φ b = mix φ + sign b * ((φ true - φ false)/2) := by
    cases b <;> simp [mix,sign] <;> ring
  unfold mean
  rw [sum_congr rfl fun g _ => h (ξ g),sum_add_distrib,← sum_mul]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem sway_nonneg (ξ : Fin G → Bool) : 0 ≤ sway ξ := div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

theorem sway_le_one (ξ : Fin G → Bool) : sway ξ ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have (b : Bool) : |sign b| = 1 := by cases b <;> simp [sign]
  simp [this]

theorem mean_near {φ : Bool → ℝ} (hφ : ∀ b, 0 ≤ φ b) (hG : 0 < G) (ξ : Fin G → Bool) :
    |mean φ ξ - mix φ| ≤ sway ξ * mix φ := by
  have h1 : |(φ true - φ false)/2| ≤ mix φ := by
    have := hφ true; have := hφ false
    unfold mix
    rw [abs_le]; constructor <;> linarith
  rw [mean_split φ hG,add_sub_cancel_left,abs_mul,abs_div,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left h1 (sway_nonneg ξ)

theorem mean_upper {φ : Bool → ℝ} (hφ : ∀ b, 0 ≤ φ b) (hG : 0 < G) (ξ : Fin G → Bool) :
    mean φ ξ ≤ (1+sway ξ) * mix φ := by linarith [(abs_le.mp (mean_near hφ hG ξ)).2]

theorem mean_lower {φ : Bool → ℝ} (hφ : ∀ b, 0 ≤ φ b) (hG : 0 < G) (ξ : Fin G → Bool) :
    (1-sway ξ) * mix φ ≤ mean φ ξ := by linarith [(abs_le.mp (mean_near hφ hG ξ)).1]

theorem square_mean : coins (G:=G) (fun ξ => (∑ g, sign (ξ g))^2) = G := by
  have h1 (ξ : Fin G → Bool) : (∑ g, sign (ξ g))^2 = ∑ g, ∑ g', sign (ξ g) * sign (ξ g') := by
    rw [sq,sum_mul_sum]
  simp only [coins,h1]
  rw [sampled_sum]
  simp only [sampled_sum]
  have h2 (g g' : Fin G) : sampled (T:=G) (fun _ : Bool => (1:ℝ)/2)
      (fun ξ => sign (ξ g) * sign (ξ g')) = if g = g' then 1 else 0 := by
    split
    · rename_i h
      subst h
      rw [sampled_one_draw coin_total g fun b => sign b * sign b]
      norm_num [sign]
    · rename_i h
      rw [sampled_two_draws coin_total h]
      simp [sign]
  simp only [h2]
  simp

theorem coins_affine (a b : ℝ) (F : (Fin G → Bool) → ℝ) :
    coins (fun ξ => a + b * F ξ) = a + b * coins F := by
  unfold coins
  rw [sampled_add (fun _ => a) fun ξ => b * F ξ,sampled_mul,sampled_const coin_total]

theorem sway_mean (hG : 0 < G) : coins (G:=G) sway ≤ 1/√G := by
  have hG' : (0:ℝ) < G := Nat.cast_pos.mpr hG
  have hs := sqrt_pos.mpr hG'
  have hss := mul_self_sqrt hG'.le
  have h1 (ξ : Fin G → Bool) : sway ξ ≤ (1/2*(1/√G)) + (1/2*(√G/(G*G))) * (∑ g, sign (ξ g))^2 := by
    unfold sway
    set a := |∑ g, sign (ξ g)|
    have ha : (∑ g, sign (ξ g))^2 = a^2 := (sq_abs _).symm
    rw [ha]
    have key (t : ℝ) (ht : 0 < t) : (1/2*(1/t)) + (1/2*(t/((t*t)*(t*t)))) * a^2 - a/(t*t) =
        (t - a)^2/(2*(t*t)*t) := by
      field_simp; ring
    have e := key _ hs
    rw [hss] at e
    have : 0 ≤ (√(G:ℝ) - a)^2/(2*G*√G) := by positivity
    linarith
  refine (coins_mono h1).trans (le_of_eq ?_)
  rw [coins_affine,square_mean]
  have : √(G:ℝ)/(G*G)*G = 1/√G := by
    field_simp
    rw [sq,hss]
  rw [mul_assoc,this]
  ring

/-- Turning one bit on pairs the vectors where it is off with those where it is on. -/
theorem coins_flip (g : Fin G) (F : (Fin G → Bool) → ℝ) :
    coins (fun ξ => if ξ g then 0 else F (Function.update ξ g true)) =
      coins (fun ξ => if ξ g then F ξ else 0) := by
  have hinv : Function.Involutive fun ξ : Fin G → Bool => Function.update ξ g (!ξ g) := by
    intro ξ; simp
  unfold coins sampled
  rw [← Equiv.sum_comp (hinv.toPerm)]
  refine sum_congr rfl fun ξ _ => ?_
  congr 1
  simp only [Function.Involutive.coe_toPerm,Function.update_self,Function.update_idem]
  cases h : ξ g <;> simp
  rw [← h,Function.update_eq_self]

#print axioms JointRanks.Rankings.sway_mean
#print axioms JointRanks.Rankings.coins_flip
end JointRanks.Rankings
