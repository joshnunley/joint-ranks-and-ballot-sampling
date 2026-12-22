import RareGain

/-! Complete draws: every rule satisfies the averaged bounds of `rare_lower`. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p : ℝ} {limit : Asked T (L+o) → Prop}

theorem mem_lead {G : Perm (Fin L)} {c : Fin L} : c ∈ lead h G ↔ ∃ i : Fin L, i.val < h ∧ G i = c := by
  simp [lead,top]

theorem lead_companion {A : Finset (Fin L)} {a c : Fin L} {G : Perm (Fin L)}
    (h0 : rowLaw p h A a G ≠ 0) (ha : a ∈ lead h G) (hc : c ∈ lead h G) (hca : c ≠ a) : c ∉ A := by
  obtain ⟨i,hi,hia⟩ := mem_lead.mp ha
  obtain ⟨j,hj,hjc⟩ := mem_lead.mp hc
  have h1 : G ∉ onlyIn h (A.erase a) := fun hG => by
    have := (mem_filter.mp hG).2 i hi
    rw [hia] at this
    exact notMem_erase _ _ this
  have h2 : G ∈ markedIn h A a := by
    by_contra hG
    exact h0 (by unfold rowLaw; rw [if_neg h1,if_neg hG,add_zero])
  obtain ⟨k,hk,hka,hr⟩ := (mem_filter.mp h2).2
  rw [← hjc]
  exact hr j hj fun e => hca (by rw [← hjc,e,hka])

theorem seen_le (G : Perm (Fin L)) (c : Fin L) :
    (if c ∈ lead h G then (1:ℝ) else 0) ≤ ∑ i ∈ top L h, if G i = c then 1 else 0 := by
  split
  · rename_i hc
    obtain ⟨i,hi,hic⟩ := mem_lead.mp hc
    calc (1:ℝ) = if G i = c then 1 else 0 := by rw [if_pos hic]
      _ ≤ _ := single_le_sum (f:=fun i => if G i = c then (1:ℝ) else 0)
        (fun _ _ => by split <;> norm_num) (mem_filter.mpr ⟨mem_univ _,hi⟩)
  · exact sum_nonneg fun _ _ => by split <;> norm_num

variable (hs : Sizes L K h p) {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L} (ha : a ∈ A)

include hs in
theorem chance_seen {c : Fin L} {e : ℝ}
    (hc : ∀ i : Fin L, i.val < h → (∑ G, rowLaw p h A a G * if G i = c then 1 else 0) ≤ e) :
    (∑ G, rowLaw p h A a G * if c ∈ lead h G then 1 else 0) ≤ h*e := by
  have hln := rowLaw_nonneg hs.p0 hs.p1 h A a
  calc _ ≤ ∑ G, rowLaw p h A a G * ∑ i ∈ top L h, if G i = c then 1 else 0 :=
        sum_le_sum fun G _ => mul_le_mul_of_nonneg_left (seen_le G c) (hln G)
    _ = ∑ i ∈ top L h, ∑ G, rowLaw p h A a G * if G i = c then 1 else 0 := by
        simp only [mul_sum]; exact sum_comm
    _ ≤ ∑ _i ∈ top L h, e := sum_le_sum fun i hi => hc i (mem_filter.mp hi).2
    _ = _ := by rw [sum_const,top_card hs.le,nsmul_eq_mul]

open Classical in
include hs hA ha in
/-- Two draws rarely share a companion of the distinguished name. -/
theorem stale_chance :
    sampled (T:=T) (rowLaw p h A a) (fun x => if Fresh (fun j => lead h (x j)) a then 0 else 1) ≤
      (T:ℝ)*((T:ℝ)-1)*((h*p)^2/((L:ℝ)-K)) := by
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  have hp0 := hs.p0
  have hh : (0:ℝ) < h := Nat.cast_pos.mpr hs.pos
  have hKL : (0:ℝ) < (L:ℝ)-K := by
    have : (K:ℝ)+1 ≤ L := by exact_mod_cast (by omega : K+1 ≤ L)
    linarith
  have hln := rowLaw_nonneg hs.p0 hs.p1 h A a
  have ht := rowLaw_total hs hA ha
  let P : Finset (Fin T × Fin T) := (univ : Finset (Fin T)).offDiag
  let s (c : Fin L) (G : Perm (Fin L)) : ℝ := if c ∈ lead h G then 1 else 0
  have hs0 (c G) : 0 ≤ s c G := by unfold s; split <;> norm_num
  have h1 : sampled (T:=T) (rowLaw p h A a)
      (fun x => if Fresh (fun j => lead h (x j)) a then 0 else 1) ≤
      sampled (T:=T) (rowLaw p h A a) fun x => ∑ ij ∈ P, ∑ c ∈ univ \ A,
        s a (x ij.1) * s c (x ij.1) * s c (x ij.2) := by
    refine sum_le_sum fun x _ => ?_
    by_cases hz : ∏ j, rowLaw p h A a (x j) = 0
    · rw [hz,zero_mul,zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => hln _)
      have hnn : ∀ ij ∈ P, 0 ≤ ∑ c ∈ univ \ A, s a (x ij.1) * s c (x ij.1) * s c (x ij.2) :=
        fun ij _ => sum_nonneg fun c _ => mul_nonneg (mul_nonneg (hs0 _ _) (hs0 _ _)) (hs0 _ _)
      dsimp only
      split
      · exact sum_nonneg hnn
      · rename_i hf
        unfold Fresh at hf
        push Not at hf
        obtain ⟨j,hj,i,hij,hd⟩ := hf
        obtain ⟨c,hc,hci⟩ := not_disjoint_iff.mp hd
        obtain ⟨hca,hcj⟩ := mem_erase.mp hc
        have hcA := lead_companion (prod_ne_zero_iff.mp hz j (mem_univ j)) hj hcj hca
        have hm : (j,i) ∈ P := mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hij.symm⟩
        refine le_trans ?_ (single_le_sum hnn hm)
        refine le_trans ?_ (single_le_sum (f:=fun c => s a (x j) * s c (x j) * s c (x i))
          (fun c _ => mul_nonneg (mul_nonneg (hs0 _ _) (hs0 _ _)) (hs0 _ _))
          (mem_sdiff.mpr ⟨mem_univ c,hcA⟩))
        simp [s,hj,hcj,hci]
  refine h1.trans ?_
  rw [sampled_sum]
  have h2 : ∀ ij ∈ P, sampled (T:=T) (rowLaw p h A a) (fun x => ∑ c ∈ univ \ A,
      s a (x ij.1) * s c (x ij.1) * s c (x ij.2)) ≤ (h*p)^2/((L:ℝ)-K) := by
    intro ij hij
    rw [sampled_sum]
    have e1 : ∀ c ∈ univ \ A, sampled (T:=T) (rowLaw p h A a)
        (fun x => s a (x ij.1) * s c (x ij.1) * s c (x ij.2)) ≤
        (∑ G, rowLaw p h A a G * (s a G * s c G)) * (h*(p/((L:ℝ)-K))) := by
      intro c hc
      have hcA := (mem_sdiff.mp hc).2
      have hca : c ≠ a := fun e => hcA (e ▸ ha)
      rw [sampled_two_draws ht (mem_offDiag.mp hij).2.2 (fun G => s a G * s c G) (s c)]
      refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun G _ =>
        mul_nonneg (hln G) (mul_nonneg (hs0 _ _) (hs0 _ _)))
      refine chance_seen hs fun i hi => ?_
      have := chance_other hs hA ha hi hca
      rwa [if_neg hcA] at this
    refine (sum_le_sum e1).trans ?_
    rw [← sum_mul,sum_comm]
    have e2 (G : Perm (Fin L)) : ∑ c ∈ univ \ A, rowLaw p h A a G * (s a G * s c G) ≤
        h * (rowLaw p h A a G * s a G) := by
      rw [← mul_sum,← mul_sum,← mul_assoc,mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hln G) (hs0 _ _))
      calc ∑ c ∈ univ \ A, s c G ≤ ∑ c, s c G :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ => hs0 c G
        _ = (lead h G).card := by simp [s]
        _ = h := by rw [lead_card hs.le]
    have e3 : ∑ G, rowLaw p h A a G * s a G ≤ h*(p/h) :=
      chance_seen hs fun i hi => (chance_a hs hA ha hi).le
    have e4 : ∑ G, ∑ c ∈ univ \ A, rowLaw p h A a G * (s a G * s c G) ≤ h*p := by
      refine (sum_le_sum fun G _ => e2 G).trans ?_
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left (e3.trans (le_of_eq ?_)) hh.le
      field_simp
    refine (mul_le_mul_of_nonneg_right e4 (by positivity)).trans (le_of_eq ?_)
    ring
  refine (sum_le_sum h2).trans (le_of_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  congr 1
  unfold P
  rw [offDiag_card,card_univ,Fintype.card_fin,Nat.cast_sub (Nat.le_mul_self T)]
  push_cast
  ring

/-- The comparison between seen and plain lists, for lists of h names. -/
def Compared (L K h T : ℕ) (p κ : ℝ) : Prop :=
  ∀ N : Fin T → Finset (Fin L), (∀ j, (N j).card = h) → ∀ a, Fresh N a →
    ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, seenRow p h K A a (N j) ≤
      κ * ∑ A ∈ powersetCard K univ with a ∈ A, ∏ j, plainRow p K A (N j)

def plainLaw (p : ℝ) (K h : ℕ) (A : Finset (Fin L)) (G : Perm (Fin L)) : ℝ :=
  plainRow p K A (lead h G) / tail L h

theorem plainLaw_nonneg (hs : Sizes L K h p) (A : Finset (Fin L)) (G : Perm (Fin L)) :
    0 ≤ plainLaw p K h A G :=
  div_nonneg (plainRow_nonneg hs.p0 hs.p1 _ _) (tail_pos hs.le).le

open Classical in
theorem draws_bound {κ : ℝ} (hκ : 0 ≤ κ) (hs : Sizes L K h p) (hc : Compared L K h T p κ)
    (q : Fin L → (Fin T → Perm (Fin L)) → ℝ) (hq0 : ∀ a x, 0 ≤ q a x) (hq1 : ∀ a x, q a x ≤ 1) :
    ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A, sampled (rowLaw p h A a) (q a) ≤
      κ * (∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A, sampled (plainLaw p K h A) (q a)) +
      ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A, sampled (T:=T) (rowLaw p h A a)
        (fun x => if Fresh (fun j => lead h (x j)) a then 0 else 1) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  have h1 : ∑ A ∈ powersetCard K univ with a ∈ A, sampled (rowLaw p h A a)
      (fun x => if Fresh (fun j => lead h (x j)) a then q a x else 0) ≤
      κ * ∑ A ∈ powersetCard K univ with a ∈ A, sampled (plainLaw p K h A) (q a) := by
    unfold sampled
    rw [sum_comm,sum_comm (s:=filter _ _),mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_mul,← sum_mul,← mul_assoc]
    dsimp only
    by_cases hf : Fresh (fun j => lead h (x j)) a
    · rw [if_pos hf]
      refine mul_le_mul_of_nonneg_right ?_ (hq0 a x)
      have h2 := hc (fun j => lead h (x j)) (fun j => lead_card hs.le _) a hf
      have ht := tail_pos hs.le
      calc _ ≤ ∑ A ∈ powersetCard K univ with a ∈ A,
            (∏ j, seenRow p h K A a (lead h (x j)))/(tail L h)^T := by
            refine sum_le_sum fun A hA => ?_
            obtain ⟨hA,ha⟩ := mem_filter.mp hA
            refine (prod_le_prod (fun j _ => rowLaw_nonneg hs.p0 hs.p1 _ _ _ _) fun j _ =>
              rowLaw_le hs (mem_powersetCard.mp hA).2 ha (x j)).trans (le_of_eq ?_)
            rw [prod_div_distrib]; simp
        _ = (∑ A ∈ powersetCard K univ with a ∈ A,
            ∏ j, seenRow p h K A a (lead h (x j)))/(tail L h)^T := (sum_div _ _ _).symm
        _ ≤ (κ * ∑ A ∈ powersetCard K univ with a ∈ A,
            ∏ j, plainRow p K A (lead h (x j)))/(tail L h)^T :=
            div_le_div_of_nonneg_right h2 (by positivity)
        _ = _ := by
            rw [mul_div_assoc,sum_div]
            congr 1
            refine sum_congr rfl fun A _ => ?_
            unfold plainLaw
            rw [prod_div_distrib]; simp
    · rw [if_neg hf,mul_zero]
      exact mul_nonneg (mul_nonneg hκ (sum_nonneg fun A _ => prod_nonneg fun j _ =>
        plainLaw_nonneg hs A _)) (hq0 a x)
  refine le_trans ?_ (add_le_add_left h1 _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun A _ => ?_
  rw [← sampled_add]
  refine sampled_mono (rowLaw_nonneg hs.p0 hs.p1 h A a) fun x => ?_
  split
  · simp
  · simpa using hq1 a x

theorem sampled_total {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (h0 : ∀ ω, 0 ≤ w ω)
    (h1 : ∑ ω, w ω ≤ 1) : sampled (T:=T) w (fun _ => 1) ≤ 1 := by
  simp only [sampled,mul_one]
  rw [← Fintype.prod_sum fun (_ : Fin T) ω => w ω]
  exact prod_le_one (fun _ _ => sum_nonneg fun ω _ => h0 ω) fun _ _ => h1

/-- Chance that two of the draws share a companion, scaled by K. -/
def stale (L K h T : ℕ) (p : ℝ) : ℝ := K*((T:ℝ)*((T:ℝ)-1)*((h*p)^2/((L:ℝ)-K)))

theorem draws_hyp {κ : ℝ} (hκ : 0 ≤ κ) (hs : Sizes L K h p) (hc : Compared L K h T p κ)
    (r : Rule T (L+o) limit) : ∃ X : ℝ, 0 ≤ X ∧ X ≤ 1 ∧
      ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, selects p hs.le r A a ≤
        ((powersetCard K (univ : Finset (Fin L))).card : ℝ) * (κ*X+stale L K h T p) ∧
      ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, leaves p hs.le r A a ≤
        ((powersetCard K (univ : Finset (Fin L))).card : ℝ) * K * (κ*(1-X)+stale L K h T p) := by
  classical
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  set D : ℝ := ((powersetCard K (univ : Finset (Fin L))).card : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)))
  let out (x : Fin T → Perm (Fin L)) : Fin (L+o) → ℝ := r.output fun j => ballot hs.le (x j)
  have ho (x) : Reading.lottery (out x) := r.output_lottery _
  let qB (x : Fin T → Perm (Fin L)) : ℝ := ∑ d, out x (poolName o d)
  let qO (x : Fin T → Perm (Fin L)) : ℝ := ∑ t, out x (outName L t)
  have hBO (x) : qB x + qO x = 1 := by
    have := (ho x).2
    rwa [sum_names] at this
  have hB0 (x) : 0 ≤ qB x := sum_nonneg fun _ _ => (ho x).1 _
  have hO0 (x) : 0 ≤ qO x := sum_nonneg fun _ _ => (ho x).1 _
  let S (A : Finset (Fin L)) (q : (Fin T → Perm (Fin L)) → ℝ) : ℝ := sampled (plainLaw p K h A) q
  have hpl (A : Finset (Fin L)) := plainLaw_nonneg (h:=h) hs A
  have hS1 (A) (hA : A ∈ powersetCard K (univ : Finset (Fin L))) : S A qB + S A qO ≤ 1 := by
    unfold S
    rw [← sampled_add]
    simp only [hBO]
    exact sampled_total (hpl A) (plain_total hs.p0 hs.p1 hs.le (mem_powersetCard.mp hA).2)
  have hSB (A) : 0 ≤ S A qB := sampled_nonneg (hpl A) hB0
  have hSO (A) : 0 ≤ S A qO := sampled_nonneg (hpl A) hO0
  let X : ℝ := (∑ A ∈ powersetCard K univ, S A qB)/D
  have hX : ∑ A ∈ powersetCard K univ, S A qB = D*X := by unfold X; field_simp
  have hXO : ∑ A ∈ powersetCard K univ, S A qO ≤ D*(1-X) := by
    have : ∑ A ∈ powersetCard K univ, (S A qB + S A qO) ≤
        ∑ _A ∈ powersetCard K (univ : Finset (Fin L)), (1:ℝ) := sum_le_sum hS1
    rw [sum_add_distrib,hX,sum_const,nsmul_eq_mul,mul_one] at this
    linarith
  set b := (T:ℝ)*((T:ℝ)-1)*((h*p)^2/((L:ℝ)-K))
  have hstale : ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A, sampled (T:=T) (rowLaw p h A a)
        (fun x => if Fresh (fun j => lead h (x j)) a then 0 else 1) ≤ D*K*b := by
    refine (sum_le_sum fun a _ => sum_le_sum fun A hA => ?_).trans_eq (pair_const b)
    obtain ⟨hA,ha⟩ := mem_filter.mp hA
    exact stale_chance hs (mem_powersetCard.mp hA).2 ha
  have hb : 0 ≤ b := by
    have h1 : 0 ≤ (T:ℝ)*((T:ℝ)-1) := by
      rcases Nat.eq_zero_or_pos T with h | h
      · simp [h]
      · have : (1:ℝ) ≤ T := by exact_mod_cast h
        exact mul_nonneg (by linarith) (by linarith)
    have hKL : (0:ℝ) ≤ (L:ℝ)-K := by
      have : (K:ℝ) ≤ L := by exact_mod_cast (by omega : K ≤ L)
      linarith
    exact mul_nonneg h1 (div_nonneg (sq_nonneg _) hKL)
  have he : stale L K h T p = K*b := rfl
  refine ⟨X,div_nonneg (sum_nonneg fun A _ => hSB A) hD.le,?_,?_,?_⟩
  · have := (sum_nonneg fun A _ => hSO A).trans hXO
    nlinarith
  · have h1 := draws_bound hκ hs hc (fun a x => out x (poolName o a)) (fun a x => (ho x).1 _)
      (fun a x => by
        have := single_le_sum (fun c _ => (ho x).1 c) (mem_univ (poolName o a))
        rwa [(ho x).2] at this)
    have h2 : ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A,
        sampled (plainLaw p K h A) (fun x => out x (poolName o a)) ≤ D*X := by
      rw [pair_sum fun A a => sampled (plainLaw p K h A) (fun x => out x (poolName o a)),← hX]
      refine sum_le_sum fun A _ => ?_
      rw [← sampled_sum]
      exact sampled_mono (hpl A) fun x =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => (ho x).1 _
    have h3 := mul_le_mul_of_nonneg_left h2 hκ
    rw [he]
    refine h1.trans ?_
    linarith
  · have h1 := draws_bound hκ hs hc (fun _ x => qO x) (fun a x => hO0 x)
      (fun a x => by linarith [hBO x,hB0 x])
    have h2 : ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A,
        sampled (plainLaw p K h A) qO ≤ D*K*(1-X) := by
      rw [pair_sum fun A _ => sampled (plainLaw p K h A) qO]
      have : ∀ A ∈ powersetCard K (univ : Finset (Fin L)), ∑ _a ∈ A, S A qO = K * S A qO := by
        intro A hA
        rw [sum_const,(mem_powersetCard.mp hA).2,nsmul_eq_mul]
      change ∑ A ∈ powersetCard K univ, ∑ _a ∈ A, S A qO ≤ _
      rw [sum_congr rfl this,← mul_sum]
      calc _ ≤ (K:ℝ)*(D*(1-X)) := mul_le_mul_of_nonneg_left hXO (by linarith)
        _ = _ := by ring
    have h3 := mul_le_mul_of_nonneg_left h2 hκ
    have h4 : D*K*b ≤ D*K*(K*b) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hb hK)
        (mul_nonneg hD.le (by linarith))
    rw [he]
    refine h1.trans ?_
    linarith

#print axioms JointRanks.Rare.draws_hyp
#print axioms JointRanks.Rare.stale_chance
#print axioms JointRanks.Rare.draws_bound
end JointRanks.Rare
