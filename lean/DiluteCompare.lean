import DiluteLaw
import SwapRoom

/-! Comparison of the two experiments for fixed lists of names seen. Lists that
show the distinguished name a may each contain one companion seen elsewhere.
Few of the names seen may belong to the hidden set. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h T : ℕ} {p ρ : ℝ} {A N Q : Finset (Fin L)} {a c y : Fin L}

theorem back_value (A N : Finset (Fin L)) : backW (univ \ A) N =
    if Disjoint N A then 1/falling (L-A.card) N.card else 0 := by
  rw [backW_eq,ground_card rfl]
  have : N ⊆ univ \ A ↔ Disjoint N A := by rw [subset_sdiff]; simp
  simp only [this]

theorem even_value (A N : Finset (Fin L)) : evenW p ρ A N =
    (1-p) * mix ρ A.card (L-A.card) (N ∩ A).card (N.card-(N ∩ A).card) +
      p * if Disjoint N A then 1/falling (L-A.card) N.card else 0 := by
  unfold evenW
  rw [back_value]
  unfold pairW
  have h1 : N ⊆ A ∪ (univ \ A) := by rw [union_sdiff_of_subset (subset_univ _)]; exact subset_univ _
  have h2 : (N ∩ (univ \ A)).card = N.card-(N ∩ A).card := by
    rw [← card_sdiff_of_subset (inter_subset_left : N ∩ A ⊆ N)]
    congr 1; ext x; simp
  rw [if_pos h1,h2,ground_card rfl]

theorem blind_inter (hN : N ⊆ Q) (hc : c ∉ Q) (hy : y ∉ Q) :
    N ∩ insert c (A.erase y) = N ∩ A := by
  ext x
  simp only [mem_inter,mem_insert,mem_erase]
  constructor
  · rintro ⟨hx,h | h⟩
    · exact absurd (hN hx) (h ▸ hc)
    · exact ⟨hx,h.2⟩
  · rintro ⟨hx,h⟩
    exact ⟨hx,.inr ⟨fun e => hy (e ▸ hN hx),h⟩⟩

theorem even_blind (hN : N ⊆ Q) : Blind Q (evenW p ρ · N) := by
  intro A c hc y hy hyQ hcA
  have h1 := blind_inter (A:=A) hN hc hyQ
  have h2 : (insert c (A.erase y)).card = A.card := by
    rw [card_insert_of_notMem fun e => hcA (mem_of_mem_erase e),card_erase_of_mem hy]
    have := card_pos.mpr ⟨y,hy⟩
    omega
  simp only [even_value,h1,h2,disjoint_iff_inter_eq_empty]

/-- A row without a. -/
theorem veil_row (hs : Dilute L K h p ρ) (hA : A.card = K) (ha : a ∈ A) (haN : a ∉ N)
    (hN : (N ∩ A).card < K) :
    veilW p ρ h A a N ≤ (1-((N ∩ A).card:ℝ)/K)⁻¹ * evenW p ρ A N := by
  have hK : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hx : ((N ∩ A).card:ℝ) < K := by exact_mod_cast hN
  have hd : 0 < (K:ℝ)-(N ∩ A).card := by linarith
  have e1 : (1-((N ∩ A).card:ℝ)/K)⁻¹ = K/(K-(N ∩ A).card) := by field_simp
  have e2 : (1:ℝ) ≤ K/(K-(N ∩ A).card) := by
    rw [le_div_iff₀ hd]; linarith [(Nat.cast_nonneg (N ∩ A).card : (0:ℝ) ≤ (N ∩ A).card)]
  have hq : 0 ≤ 1-p := by linarith [hs.p1]
  have h1 : pairW ρ (A.erase a) (univ \ A) N = K/(K-(N ∩ A).card) * pairW ρ A (univ \ A) N := by
    have i1 : N ⊆ A.erase a ∪ (univ \ A) := fun x hx => by
      by_cases hxA : x ∈ A
      · exact mem_union_left _ (mem_erase.mpr ⟨fun e => haN (e ▸ hx),hxA⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hxA⟩)
    have i2 : N ⊆ A ∪ (univ \ A) := by
      rw [union_sdiff_of_subset (subset_univ _)]; exact subset_univ _
    have i3 : N ∩ A.erase a = N ∩ A := by
      ext x; simp only [mem_inter,mem_erase]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,fun e => haN (e ▸ h.1),h.2⟩⟩
    unfold pairW
    rw [if_pos i1,if_pos i2,i3,card_erase_of_mem ha,hA]
    unfold mix
    have f1 := falling_shift hN
    have f2 : 0 < falling (K-1) (N ∩ A).card := falling_pos (by omega)
    have f3 : 0 < falling K (N ∩ A).card := falling_pos hN.le
    have f4 : falling K (N ∩ A).card = K*falling (K-1) (N ∩ A).card/(K-(N ∩ A).card) := by
      rw [eq_div_iff hd.ne']; exact f1
    rw [f4]
    by_cases f5 : falling (univ \ A).card (N ∩ (univ \ A)).card = 0
    · simp [f5]
    · field_simp
  have h2 : markW h (univ \ A) a N ≤ backW (univ \ A) N := by
    have hh : (0:ℝ) < h := Nat.cast_pos.mpr hs.pos
    unfold markW
    rw [if_neg haN]
    refine mul_le_of_le_one_left (backW_nonneg _ _) ?_
    rw [div_le_one hh]
    exact_mod_cast Nat.sub_le _ _
  have h3 := backW_nonneg (univ \ A) N
  unfold veilW evenW
  rw [e1,h1,mul_add]
  refine add_le_add (le_of_eq (by ring)) ?_
  calc _ ≤ p * backW (univ \ A) N := mul_le_mul_of_nonneg_left h2 hs.p0
    _ ≤ _ := le_mul_of_one_le_left (mul_nonneg hs.p0 h3) e2

/-- A row with a. -/
theorem veil_seen (ha : a ∈ A) (haN : a ∈ N) : veilW p ρ h A a N =
    p/h * if Disjoint (N.erase a) A then 1/falling (L-A.card) (N.card-1) else 0 := by
  unfold veilW markW
  rw [pair_a ha haN,if_pos haN,back_value,card_erase_of_mem haN]
  ring

theorem fall_drop {n d e s : ℕ} (hs : s ≤ d) (hd : d ≤ n) (he : e ≤ s) :
    falling n (s-e) * ((n:ℝ)-d)^e ≤ falling n s := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le he
  rw [Nat.add_sub_cancel_left]
  have hd' : (0:ℝ) ≤ (n:ℝ)-d := by
    have : (d:ℝ) ≤ n := by exact_mod_cast hd
    linarith
  clear he
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 := ih (by omega)
    rw [show e+1+r = (e+r)+1 by omega,falling_succ,pow_succ]
    have h2 : (n:ℝ)-d ≤ ((n-(e+r):ℕ):ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : ((e+r:ℕ):ℝ) ≤ d := by exact_mod_cast (by omega : e+r ≤ d)
      linarith
    calc _ = ((n:ℝ)-d) * (falling n r * ((n:ℝ)-d)^e) := by ring
      _ ≤ _ := mul_le_mul h2 h1 (mul_nonneg (falling_nonneg _ _) (pow_nonneg hd' _))
          (Nat.cast_nonneg _)

/-- The reference weight of a row in which a and e companions belong to A. -/
theorem even_low (hs : Dilute L K h p ρ) (hA : A.card = K) {d e : ℕ} (hd : d ≤ L-K)
    (hN : N.card ≤ d+1) (he : (N ∩ A).card = e+1) :
    (1-p)*(ρ/K) * (ρ*(((L-K:ℕ):ℝ)-d)/K)^e * (1-ρ)^(N.card-1-e) / falling (L-K) (N.card-1) ≤
      evenW p ρ A N := by
  have hs1 := hs.small
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hq : 0 ≤ 1-p := by linarith [hs.p1]
  have hr : 0 ≤ 1-ρ := by linarith [hs.r1]
  have hr0 := hs.r0
  have h1 : e+1 ≤ N.card := by rw [← he]; exact card_le_card inter_subset_left
  have h2 : e+1 ≤ K := by rw [← he,← hA]; exact card_le_card inter_subset_right
  rw [even_value,hA,he]
  have h3 : 0 ≤ p * (if Disjoint N A then 1/falling (L-K) N.card else 0) := by
    refine mul_nonneg hs.p0 ?_
    split
    · exact div_nonneg zero_le_one (falling_nonneg _ _)
    · exact le_rfl
  refine le_trans ?_ (le_add_of_nonneg_right h3)
  have f1 := fall_drop (n:=L-K) (d:=d) (e:=e) (s:=N.card-1) (by omega) hd (by omega)
  have f2 : falling K (e+1) ≤ (K:ℝ)^(e+1) := by
    unfold falling; exact_mod_cast Nat.descFactorial_le_pow K (e+1)
  have f3 : 0 < falling K (e+1) := falling_pos h2
  have f4 : 0 < falling (L-K) (N.card-1) := falling_pos (by omega)
  have f5 : 0 < falling (L-K) (N.card-1-e) := falling_pos (by omega)
  have hd' : (0:ℝ) ≤ ((L-K:ℕ):ℝ)-d := by
    have : (d:ℝ) ≤ ((L-K:ℕ):ℝ) := by exact_mod_cast hd
    linarith
  unfold mix
  rw [show N.card-(e+1) = N.card-1-e by omega]
  have e1 : (1-p)*(ρ/K) * (ρ*(((L-K:ℕ):ℝ)-d)/K)^e * (1-ρ)^(N.card-1-e) / falling (L-K) (N.card-1) =
      (1-p)*(ρ^(e+1)*(1-ρ)^(N.card-1-e)) *
        ((((L-K:ℕ):ℝ)-d)^e/(K^(e+1)*falling (L-K) (N.card-1))) := by
    rw [div_pow,mul_pow]; field_simp; ring
  rw [e1,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hq
  rw [mul_div_assoc']
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : 0 ≤ ρ^(e+1)*(1-ρ)^(N.card-1-e) := by positivity
  calc _ = ρ^(e+1)*(1-ρ)^(N.card-1-e) *
        (falling K (e+1) * (falling (L-K) (N.card-1-e) * (((L-K:ℕ):ℝ)-d)^e)) := by ring
    _ ≤ ρ^(e+1)*(1-ρ)^(N.card-1-e) * ((K:ℝ)^(e+1) * falling (L-K) (N.card-1)) := by
        refine mul_le_mul_of_nonneg_left ?_ h4
        exact mul_le_mul f2 f1 (by positivity) (by positivity)
    _ = _ := by ring

#print axioms JointRanks.Rare.even_blind
#print axioms JointRanks.Rare.veil_row
#print axioms JointRanks.Rare.even_low
end JointRanks.Rare
