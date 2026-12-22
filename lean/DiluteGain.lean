import DiluteLaw

/-! From the chance of electing the distinguished name under the law with a
less frequent group to a lower bound on the factor of every rule. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p ρ : ℝ} {limit : Asked T (L+o) → Prop}

/-- Mean utility of a candidate when a is distinguished in A. -/
def veilWorth (p ρ : ℝ) (hh : h ≤ L) (A : Finset (Fin L)) (a : Fin L) (c : Fin (L+o)) : ℝ :=
  ∑ G, veilLaw p ρ h A a G * worth hh a G c

/-- Largest mean utility of another name in the pool. -/
def veilCrumb (L K h o : ℕ) (p : ℝ) : ℝ :=
  h/((h+o:ℕ):ℝ)*(1/((K:ℝ)-1)+1/((L:ℝ)-K)) + H h*(p/((L:ℝ)-K))

variable (hs : Dilute L K h p ρ) {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L} (ha : a ∈ A)

include hA ha in
theorem veil_mean_a : veilWorth (o:=o) p ρ hs.le A a (poolName o a) = p/h * H h := by
  unfold veilWorth
  simp only [worth_a,mul_sum]
  rw [sum_comm]
  have h1 : ∀ i ∈ top L h, (∑ G, veilLaw p ρ h A a G * ((1/((i.val:ℝ)+1)) *
      if G i = a then 1 else 0)) = p/h * (1/((i.val:ℝ)+1)) := by
    intro i hi
    rw [← veil_a hs hA ha (mem_filter.mp hi).2,sum_mul]
    exact sum_congr rfl fun G _ => by ring
  rw [sum_congr rfl h1,← mul_sum,top_sum hs.le]

include hA ha in
theorem veil_mean_out (t : Fin o) :
    veilWorth p ρ hs.le A a (outName L t) ≤ 1/((h+o : ℕ):ℝ) := by
  unfold veilWorth
  calc _ ≤ ∑ G, veilLaw p ρ h A a G * (1/((h+o : ℕ):ℝ)) := sum_le_sum fun G _ =>
        mul_le_mul_of_nonneg_left (worth_out _ _ _ _) (veilLaw_nonneg hs ha G)
    _ = _ := by rw [← sum_mul,veilLaw_total hs hA ha,one_mul]

include hA ha in
theorem veil_mean_pool {c : Fin L} (hca : c ≠ a) :
    veilWorth (o:=o) p ρ hs.le A a (poolName o c) ≤ veilCrumb L K h o p := by
  have hp1 := hs.pos
  have hho : (0:ℝ) < ((h+o:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hln := veilLaw_nonneg hs ha
  have hlead (G : Perm (Fin L)) : (G.symm a).val < h ↔ a ∈ lead h G := by
    rw [mem_lead]
    exact ⟨fun e => ⟨_,e,G.apply_symm_apply a⟩,fun ⟨i,hi,he⟩ => by rwa [← he,G.symm_apply_apply]⟩
  have hstep (G : Perm (Fin L)) : veilLaw p ρ h A a G * worth hs.le a G (poolName o c) ≤
      ∑ i ∈ top L h, ((veilLaw p ρ h A a G * if G i = c then 1 else 0) * (1/((h+o:ℕ):ℝ)) +
        (veilLaw p ρ h A a G * if G i = c ∧ a ∈ lead h G then 1 else 0) * (1/((i.val:ℝ)+1))) := by
    refine (mul_le_mul_of_nonneg_left (worth_pool (o:=o) hs.le a G c) (hln G)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_assoc,mul_assoc,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hln G)
    have e1 : 0 ≤ 1/((h+o:ℕ):ℝ) := by positivity
    by_cases h1 : G i = c <;> by_cases h2 : a ∈ lead h G <;> simp only [h1,h2,hlead,and_true,
      and_false,if_true,if_false,one_mul,zero_mul,add_zero] <;> linarith
  unfold veilWorth
  calc _ ≤ ∑ G, ∑ i ∈ top L h, _ := sum_le_sum fun G _ => hstep G
    _ = ∑ i ∈ top L h, ((∑ G, veilLaw p ρ h A a G * if G i = c then 1 else 0) * (1/((h+o:ℕ):ℝ)) +
        (∑ G, veilLaw p ρ h A a G * if G i = c ∧ a ∈ lead h G then 1 else 0) *
          (1/((i.val:ℝ)+1))) := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => by rw [sum_add_distrib,sum_mul,sum_mul]
    _ ≤ ∑ i ∈ top L h, ((1/((K:ℝ)-1)+1/((L:ℝ)-K)) * (1/((h+o:ℕ):ℝ)) +
          (p/((L:ℝ)-K)) * (1/((i.val:ℝ)+1))) := sum_le_sum fun i hi => add_le_add
        (mul_le_mul_of_nonneg_right (veil_other hs hA ha (mem_filter.mp hi).2 hca) (by positivity))
        (mul_le_mul_of_nonneg_right (veil_both hs hA ha (mem_filter.mp hi).2 hca) (by positivity))
    _ = _ := by
        rw [sum_add_distrib,sum_const,top_card hs.le,← mul_sum,top_sum hs.le,nsmul_eq_mul]
        unfold veilCrumb
        ring

/-- Chance that the rule elects the distinguished name. -/
def veilPick (p ρ : ℝ) (hh : h ≤ L) (r : Rule T (L+o) limit) (A : Finset (Fin L)) (a : Fin L) : ℝ :=
  sampled (veilLaw p ρ h A a) fun x => r.output (fun j => ballot hh (x j)) (poolName o a)

include hs in
theorem veilCrumb_nonneg : 0 ≤ veilCrumb L K h o p := by
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  have hK1 : (0:ℝ) ≤ (K:ℝ)-1 := by
    have : (2:ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
    linarith
  have hKL : (0:ℝ) ≤ (L:ℝ)-K := by
    have : (K:ℝ)+1 ≤ L := by exact_mod_cast (by omega : K+1 ≤ L)
    linarith
  have := hs.p0
  have hH : 0 ≤ H h := sum_nonneg fun i _ => by positivity
  unfold veilCrumb
  positivity

include hA ha in
theorem veil_gain {q : Fin (L+o) → ℝ} (hq : Reading.lottery q) :
    ∑ c, q c * veilWorth p ρ hs.le A a c ≤
      q (poolName o a) * (p/h*H h) + (1/((h+o:ℕ):ℝ) + veilCrumb L K h o p) := by
  have hcr := veilCrumb_nonneg (o:=o) hs
  have hv : (0:ℝ) ≤ 1/((h+o:ℕ):ℝ) := by positivity
  have h1 (c : Fin (L+o)) (hc : c ≠ poolName o a) :
      veilWorth p ρ hs.le A a c ≤ 1/((h+o:ℕ):ℝ) + veilCrumb L K h o p := by
    rcases name_cases c with ⟨d,rfl⟩ | ⟨t,rfl⟩
    · have := veil_mean_pool (o:=o) hs hA ha (fun e => hc (by rw [e]) : d ≠ a)
      linarith
    · have := veil_mean_out hs hA ha t
      linarith
  rw [← add_sum_erase _ _ (mem_univ (poolName o a)),veil_mean_a hs hA ha]
  refine add_le_add_right ?_ _
  calc _ ≤ ∑ c ∈ univ.erase (poolName o a), q c * (1/((h+o:ℕ):ℝ) + veilCrumb L K h o p) :=
        sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (h1 c (mem_erase.mp hc).1) (hq.1 _)
    _ = (∑ c ∈ univ.erase (poolName o a), q c) * (1/((h+o:ℕ):ℝ) + veilCrumb L K h o p) :=
        (sum_mul _ _ _).symm
    _ ≤ 1 * _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [← hq.2]
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hq.1 _
    _ = _ := one_mul _

/-- One electorate size serves all choices of the hidden set and name. -/
theorem veil_electorate (hs : Dilute L K h p ρ) (hp : ∃ q : ℚ, (q:ℝ) = p)
    (hr : ∃ q : ℚ, (q:ℝ) = ρ) (o T : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ (limit : Asked T (L+o) → Prop) (r : Rule T (L+o) limit) (F : ℝ),
      guarantees n r F → ∀ A : Finset (Fin L), A.card = K → ∀ a ∈ A,
        p/h*H h ≤ F * sampled (veilLaw p ρ h A a) fun x =>
          ∑ c, r.output (fun j => ballot hs.le (x j)) c * veilWorth p ρ hs.le A a c := by
  obtain ⟨q,rfl⟩ := hp
  obtain ⟨s,rfl⟩ := hr
  let Θ := {θ : Finset (Fin L) × Fin L // θ.1.card = K ∧ θ.2 ∈ θ.1}
  obtain ⟨n,hn,hf⟩ := realize (Θ:=Θ) (Ω:=Perm (Fin L))
    (w:=fun θ => veilLaw (q:ℝ) (s:ℝ) h θ.1.1 θ.1.2)
    (fun θ => veilLaw_nonneg hs θ.2.2) (fun θ => veilLaw_total hs θ.2.1 θ.2.2)
    (fun θ => veil_rational h _ _)
  refine ⟨n,hn,fun limit r F hF A hA a ha => ?_⟩
  obtain ⟨f,hf⟩ := hf ⟨(A,a),hA,ha⟩
  have hw (c) : welfare (fun i => worth (o:=o) hs.le a (f i)) c =
      veilWorth (q:ℝ) (s:ℝ) hs.le A a c := by
    unfold veilWorth
    rw [← hf.mean fun G => worth hs.le a G c]
    unfold welfare
    rw [← mul_sum]; ring
  have h1 := hF (fun i => ballot hs.le (f i)) (fun i => worth hs.le a (f i))
    (fun i => worth_agrees hs.pos hs.le a (f i)) (poolName o a)
  rw [hw,veil_mean_a hs hA ha] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  unfold Reading.earned
  simp only [hw]
  exact hf.sampled fun x => ∑ c, r.output (fun j => ballot hs.le (x j)) c *
    veilWorth (q:ℝ) (s:ℝ) hs.le A a c

/-- A small averaged chance of electing the distinguished name bounds the factor below. -/
theorem veil_lower (hs : Dilute L K h p ρ) (hp : ∃ q : ℚ, (q:ℝ) = p) (hr : ∃ q : ℚ, (q:ℝ) = ρ)
    {κ : ℝ} (hκ : 0 ≤ κ) (h0 : limit fun _ => ∅)
    (hyp : ∀ r : Rule T (L+o) limit, ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A,
      veilPick p ρ hs.le r A a ≤ (powersetCard K (univ : Finset (Fin L))).card * κ) :
    p/h*H h ≤ distortion T (L+o) limit *
      (κ*(p/h*H h)/K + (1/((h+o:ℕ):ℝ) + veilCrumb L K h o p)) := by
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  obtain ⟨n,hn,he⟩ := veil_electorate hs hp hr o T
  set g := p/h*H h
  set v := 1/((h+o:ℕ):ℝ) + veilCrumb L K h o p
  have hg : 0 ≤ g := mul_nonneg (div_nonneg hs.p0 (Nat.cast_nonneg _))
    (sum_nonneg fun i _ => by positivity)
  have hv : 0 < v := by
    have h1 : (0:ℝ) < ((h+o:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    exact add_pos_of_pos_of_nonneg (by positivity) (veilCrumb_nonneg hs)
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  set D : ℝ := ((powersetCard K (univ : Finset (Fin L))).card : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (card_pos.mpr
    (powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)))
  have key (r : Rule T (L+o) limit) (F : ℝ) (hF0 : 0 ≤ F) (hF : guarantees n r F) :
      g ≤ F * (κ*g/K + v) := by
    have h1 (A) (hA : A ∈ powersetCard K (univ : Finset (Fin L))) (a) (ha : a ∈ A) :
        g ≤ F * (veilPick p ρ hs.le r A a * g + v) := by
      have hA := (mem_powersetCard.mp hA).2
      refine (he limit r F hF A hA a ha).trans (mul_le_mul_of_nonneg_left ?_ hF0)
      refine (sampled_mono (veilLaw_nonneg hs ha) fun x =>
        veil_gain hs hA ha (r.output_lottery _)).trans (le_of_eq ?_)
      rw [sampled_add,sampled_const (veilLaw_total hs hA ha)]
      unfold veilPick
      congr 1
      exact sampled_mul_right _ _
    have h2 : ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A, g ≤
        ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A,
          F * (veilPick p ρ hs.le r A a * g + v) :=
      sum_le_sum fun a _ => sum_le_sum fun A hA =>
        h1 A (mem_filter.mp hA).1 a (mem_filter.mp hA).2
    rw [pair_const] at h2
    simp only [← mul_sum,sum_add_distrib,← sum_mul] at h2
    have h3 := pair_const (L:=L) (K:=K) v
    rw [h3] at h2
    refine le_of_mul_le_mul_left (h2.trans ?_) (show 0 < D*K by positivity)
    have h4 := mul_le_mul_of_nonneg_right (hyp r) hg
    calc _ ≤ F * (D*κ*g + D*K*v) := mul_le_mul_of_nonneg_left (by linarith) hF0
      _ = D*K*(F * (κ*g/K + v)) := by field_simp
      _ = _ := rfl
  have hS : 0 < κ*g/K + v := by positivity
  rw [← div_le_iff₀ hS]
  exact le_distortion (by omega) h0 hn fun r G hG hr => (div_le_iff₀ hS).mpr (key r G hG hr)

#print axioms JointRanks.Rare.veil_lower
end JointRanks.Rare
