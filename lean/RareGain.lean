import RareElection

/-! From the chances of electing the distinguished name, and of electing a name
outside the pool, to a lower bound on the factor of every rule. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o T : ℕ} {p : ℝ} {limit : Asked T (L+o) → Prop}

/-- Chance that the rule elects the distinguished name. -/
def selects (p : ℝ) (hh : h ≤ L) (r : Rule T (L+o) limit) (A : Finset (Fin L)) (a : Fin L) : ℝ :=
  sampled (rowLaw p h A a) fun x => r.output (fun j => ballot hh (x j)) (poolName o a)

/-- Chance that the rule elects a name outside the pool. -/
def leaves (p : ℝ) (hh : h ≤ L) (r : Rule T (L+o) limit) (A : Finset (Fin L)) (a : Fin L) : ℝ :=
  sampled (rowLaw p h A a) fun x => ∑ t, r.output (fun j => ballot hh (x j)) (outName L t)

theorem sampled_mul_right {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (f : (Fin T → Ω) → ℝ) (c : ℝ) :
    sampled w (fun x => f x * c) = sampled w f * c := by
  rw [mul_comm,← sampled_mul]
  exact congrArg _ (funext fun x => mul_comm _ _)

theorem pair_sum (f : Finset (Fin L) → Fin L → ℝ) :
    ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, f A a =
      ∑ A ∈ powersetCard K univ, ∑ a ∈ A, f A a := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem pair_const (c : ℝ) :
    ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A, c =
      (powersetCard K (univ : Finset (Fin L))).card * K * c := by
  rw [pair_sum fun _ _ => c]
  have : ∀ A ∈ powersetCard K (univ : Finset (Fin L)), ∑ _a ∈ A, c = K*c := by
    intro A hA
    rw [sum_const,(mem_powersetCard.mp hA).2,nsmul_eq_mul]
  rw [sum_congr rfl this,sum_const,nsmul_eq_mul]
  ring

variable (hs : Sizes L K h p)

theorem crumb_nonneg (hs : Sizes L K h p) : 0 ≤ crumb L K h o p := by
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
  unfold crumb
  positivity

theorem gain_le {q : Fin (L+o) → ℝ} (hq : Reading.lottery q) {A : Finset (Fin L)} (hA : A.card = K)
    {a : Fin L} (ha : a ∈ A) :
    ∑ c, q c * meanWorth p hs.le A a c ≤
      q (poolName o a) * (p/h*H h) + (∑ t, q (outName L t)) * (1/((h+o:ℕ):ℝ)) +
        crumb L K h o p := by
  have hcr := crumb_nonneg (o:=o) hs
  rw [sum_names,sum_mul]
  have h1 : ∑ t, q (outName L t) * meanWorth p hs.le A a (outName L t) ≤
      ∑ t, q (outName L t) * (1/((h+o:ℕ):ℝ)) :=
    sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (mean_out hs hA ha t) (hq.1 _)
  have h2 : ∑ d, q (poolName o d) * meanWorth p hs.le A a (poolName o d) ≤
      q (poolName o a) * (p/h*H h) + crumb L K h o p := by
    rw [← add_sum_erase _ _ (mem_univ a),mean_a hs hA ha]
    refine add_le_add_right ?_ _
    calc _ ≤ ∑ d ∈ univ.erase a, q (poolName o d) * crumb L K h o p :=
          sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
            (mean_pool hs hA ha (mem_erase.mp hd).1) (hq.1 _)
      _ = (∑ d ∈ univ.erase a, q (poolName o d)) * crumb L K h o p := (sum_mul _ _ _).symm
      _ ≤ 1 * crumb L K h o p := by
          refine mul_le_mul_of_nonneg_right ?_ hcr
          have e1 := hq.2
          rw [sum_names] at e1
          have e2 : ∑ d ∈ univ.erase a, q (poolName o d) ≤ ∑ d, q (poolName o d) :=
            sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hq.1 _
          have e3 : 0 ≤ ∑ t, q (outName L t) := sum_nonneg fun _ _ => hq.1 _
          linarith
      _ = _ := one_mul _
  linarith

/-- One electorate size serves all choices of the hidden set and name. -/
theorem electorate (hs : Sizes L K h p) (hr : ∃ q : ℚ, (q:ℝ) = p) (o T : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ (limit : Asked T (L+o) → Prop) (r : Rule T (L+o) limit) (F : ℝ),
      guarantees n r F → ∀ A : Finset (Fin L), A.card = K → ∀ a ∈ A,
        p/h*H h ≤ F * sampled (rowLaw p h A a) fun x =>
          ∑ c, r.output (fun j => ballot hs.le (x j)) c * meanWorth p hs.le A a c := by
  obtain ⟨q,rfl⟩ := hr
  let Θ := {θ : Finset (Fin L) × Fin L // θ.1.card = K ∧ θ.2 ∈ θ.1}
  obtain ⟨n,hn,hf⟩ := realize (Θ:=Θ) (Ω:=Perm (Fin L)) (w:=fun θ => rowLaw (q:ℝ) h θ.1.1 θ.1.2)
    (fun θ => rowLaw_nonneg hs.p0 hs.p1 h _ _) (fun θ => rowLaw_total hs θ.2.1 θ.2.2)
    (fun θ => law_rational h _ _)
  refine ⟨n,hn,fun limit r F hF A hA a ha => ?_⟩
  obtain ⟨f,hf⟩ := hf ⟨(A,a),hA,ha⟩
  have hw (c) : welfare (fun i => worth (o:=o) hs.le a (f i)) c = meanWorth (q:ℝ) hs.le A a c := by
    unfold meanWorth
    rw [← hf.mean fun G => worth hs.le a G c]
    unfold welfare
    rw [← mul_sum]; ring
  have h1 := hF (fun i => ballot hs.le (f i)) (fun i => worth hs.le a (f i))
    (fun i => worth_agrees hs.pos hs.le a (f i)) (poolName o a)
  rw [hw,mean_a hs hA ha] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  unfold Reading.earned
  simp only [hw]
  exact hf.sampled fun x => ∑ c, r.output (fun j => ballot hs.le (x j)) c *
    meanWorth (q:ℝ) hs.le A a c

/-- The factor of every rule is bounded below once the averaged chances of the
two profitable choices are bounded above by those of one lottery. -/
theorem rare_lower (hs : Sizes L K h p) (hr : ∃ q : ℚ, (q:ℝ) = p) {κ ε : ℝ}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (h0 : limit fun _ => ∅)
    (hyp : ∀ r : Rule T (L+o) limit, ∃ X : ℝ, 0 ≤ X ∧ X ≤ 1 ∧
      ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, selects p hs.le r A a ≤
        (powersetCard K (univ : Finset (Fin L))).card * (κ*X+ε) ∧
      ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, leaves p hs.le r A a ≤
        (powersetCard K (univ : Finset (Fin L))).card * K * (κ*(1-X)+ε)) :
    p/h*H h ≤ distortion T (L+o) limit *
      ((κ+2*ε) * max (p/h*H h/K) (1/((h+o:ℕ):ℝ)) + crumb L K h o p) := by
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  obtain ⟨n,hn,he⟩ := electorate hs hr o T
  set g := p/h*H h
  set v := 1/((h+o:ℕ):ℝ)
  set M := max (g/K) v
  have hg : 0 ≤ g := mul_nonneg (div_nonneg hs.p0 (Nat.cast_nonneg _))
    (sum_nonneg fun i _ => by positivity)
  have hv : 0 ≤ v := by unfold v; positivity
  have hK : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hM : 0 ≤ M := hv.trans (le_max_right _ _)
  have hcr := crumb_nonneg (o:=o) hs
  set D : ℝ := ((powersetCard K (univ : Finset (Fin L))).card : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (card_pos.mpr (powersetCard_nonempty.mpr (by rw [card_univ,Fintype.card_fin]; omega)))
  have key (r : Rule T (L+o) limit) (F : ℝ) (hF0 : 0 ≤ F) (hF : guarantees n r F) :
      g ≤ F * ((κ+2*ε) * M + crumb L K h o p) := by
    obtain ⟨X,hX0,hX1,hsel,hout⟩ := hyp r
    have h1 (A) (hA : A ∈ powersetCard K (univ : Finset (Fin L))) (a) (ha : a ∈ A) :
        g ≤ F * (selects p hs.le r A a * g + leaves p hs.le r A a * v + crumb L K h o p) := by
      have hA := (mem_powersetCard.mp hA).2
      refine (he limit r F hF A hA a ha).trans (mul_le_mul_of_nonneg_left ?_ hF0)
      have hln := rowLaw_nonneg hs.p0 hs.p1 h A a
      refine (sampled_mono hln fun x => gain_le hs (r.output_lottery _) hA ha).trans
        (le_of_eq ?_)
      rw [sampled_add,sampled_add,sampled_const (rowLaw_total hs hA ha)]
      unfold selects leaves
      congr 2
      · exact sampled_mul_right _ _
      · exact sampled_mul_right _ _
    have h2 : ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A, g ≤
        ∑ a : Fin L, ∑ A ∈ powersetCard K univ with a ∈ A,
          F * (selects p hs.le r A a * g + leaves p hs.le r A a * v + crumb L K h o p) :=
      sum_le_sum fun a _ => sum_le_sum fun A hA =>
        h1 A (mem_filter.mp hA).1 a (mem_filter.mp hA).2
    rw [pair_const] at h2
    simp only [← mul_sum,sum_add_distrib,← sum_mul] at h2
    have h3 := pair_const (L:=L) (K:=K) (crumb L K h o p)
    rw [h3] at h2
    have h4 : D*K*g ≤ D*K*(F * ((κ+2*ε) * M + crumb L K h o p)) := by
      refine h2.trans ?_
      have e1 := mul_le_mul_of_nonneg_right hsel hg
      have e2 := mul_le_mul_of_nonneg_right hout hv
      have m1 : g ≤ K*M := by
        have := le_max_left (g/K) v
        rw [div_le_iff₀ hK] at this
        linarith
      have m2 : v ≤ M := le_max_right _ _
      have e3 : D*(κ*X+ε)*g ≤ D*(κ*X+ε)*(K*M) := mul_le_mul_of_nonneg_left m1 (by positivity)
      have hX : 0 ≤ 1-X := by linarith
      have e4 : D*K*(κ*(1-X)+ε)*v ≤ D*K*(κ*(1-X)+ε)*M :=
        mul_le_mul_of_nonneg_left m2 (by positivity)
      calc _ ≤ F * (D*(κ*X+ε)*(K*M) + D*K*(κ*(1-X)+ε)*M + D*K*crumb L K h o p) :=
            mul_le_mul_of_nonneg_left (by linarith) hF0
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  set S := (κ+2*ε) * M + crumb L K h o p
  have hS : 0 ≤ S := by positivity
  rcases hS.eq_or_lt with hz | hS
  · have hm : 0 < L+o := by omega
    obtain ⟨hF,hF'⟩ := uniform_factor (T:=T) (limit:=limit) hm h0
    obtain ⟨r,hr⟩ := hF' n hn
    have := key r _ hF hr
    rw [← hz,mul_zero] at this ⊢
    exact this
  · rw [← div_le_iff₀ hS]
    exact le_distortion (by omega) h0 hn fun r G hG hr => (div_le_iff₀ hS).mpr (key r G hG hr)

#print axioms JointRanks.Rare.rare_lower
end JointRanks.Rare
