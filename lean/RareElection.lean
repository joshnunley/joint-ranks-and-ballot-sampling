import RareTotal
import RationalLaw

/-! Ballots and utilities of the lower bound. A pool order gives the first h
names and the end of the ballot. The o names outside the pool sit between in a
fixed order. If a is among the first h names the voter shares one unit over the
names through a, and otherwise over the first h+o names. -/
noncomputable section
namespace JointRanks.Rare
open Finset Equiv JointRanks.Reading
variable {L K h o : ℕ} {p : ℝ}

def spot (L h o : ℕ) : Fin L ⊕ Fin o → Fin (L+o)
  | .inl i => if h : i.val < h then ⟨i.val,by omega⟩ else ⟨i.val+o,by omega⟩
  | .inr t => if hL : h ≤ L then ⟨h+t.val,by omega⟩ else ⟨t.val,by omega⟩

theorem spot_bijective (hh : h ≤ L) : Function.Bijective (spot L h o) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp⟩
  rintro (i | t) (j | s) he
  all_goals
    have he := congrArg Fin.val he
    simp only [spot,hh,dif_pos] at he
  · congr 1
    ext
    split at he <;> split at he <;> simp at he <;> omega
  · split at he <;> simp at he <;> omega
  · split at he <;> simp at he <;> omega
  · congr 1
    ext
    simp at he
    omega

def spots (hh : h ≤ L) : Fin L ⊕ Fin o ≃ Fin (L+o) := Equiv.ofBijective _ (spot_bijective hh)

def ballot (hh : h ≤ L) (G : Perm (Fin L)) : Ballot (L+o) :=
  ((spots hh).symm.trans (Equiv.sumCongr G (Equiv.refl _))).trans finSumFinEquiv

def poolName (o : ℕ) (c : Fin L) : Fin (L+o) := finSumFinEquiv (.inl c)
def outName (L : ℕ) (t : Fin o) : Fin (L+o) := finSumFinEquiv (.inr t)

theorem name_cases (c : Fin (L+o)) : (∃ d, c = poolName o d) ∨ ∃ t, c = outName L t := by
  rcases h : finSumFinEquiv.symm c with d | t
  · exact .inl ⟨d,(Equiv.symm_apply_eq _).mp h⟩
  · exact .inr ⟨t,(Equiv.symm_apply_eq _).mp h⟩

theorem sum_names (f : Fin (L+o) → ℝ) :
    ∑ c, f c = ∑ d, f (poolName o d) + ∑ t, f (outName L t) := by
  rw [← finSumFinEquiv.sum_comp,Fintype.sum_sum_type]
  rfl

theorem ballot_spot (hh : h ≤ L) (G : Perm (Fin L)) (i : Fin L) :
    ballot (o:=o) hh G (spots hh (.inl i)) = poolName o (G i) := by
  simp [ballot,poolName]

theorem ballot_mid (hh : h ≤ L) (G : Perm (Fin L)) (t : Fin o) :
    ballot hh G (spots hh (.inr t)) = outName L t := by
  simp [ballot,outName]

theorem pool_rank (hh : h ≤ L) (G : Perm (Fin L)) (c : Fin L) :
    ((ballot (o:=o) hh G).symm (poolName o c)).val =
      if (G.symm c).val < h then (G.symm c).val else (G.symm c).val + o := by
  have : (ballot (o:=o) hh G).symm (poolName o c) = spots hh (.inl (G.symm c)) := by
    rw [Equiv.symm_apply_eq,ballot_spot,Equiv.apply_symm_apply]
  rw [this]
  simp only [spots,Equiv.ofBijective_apply,spot]
  split <;> rfl

theorem out_rank (hh : h ≤ L) (G : Perm (Fin L)) (t : Fin o) :
    ((ballot hh G).symm (outName L t)).val = h + t.val := by
  have : (ballot hh G).symm (outName L t) = spots hh (.inr t) := by
    rw [Equiv.symm_apply_eq,ballot_mid]
  rw [this]
  simp only [spots,Equiv.ofBijective_apply,spot,hh,dif_pos]

/-- One unit shared equally over the first l names. -/
def flat {m : ℕ} (b : Ballot m) (l : ℕ) (c : Fin m) : ℝ :=
  if (b.symm c).val < l then 1/l else 0

theorem flat_agrees {m : ℕ} (b : Ballot m) {l : ℕ} (h0 : 0 < l) (hl : l ≤ m) :
    agrees b (flat b l) := by
  have hl' : (l:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
  refine ⟨fun c => by unfold flat; split <;> positivity,?_,fun i j hij => ?_⟩
  · rw [← Equiv.sum_comp b]
    simp only [flat,Equiv.symm_apply_apply]
    have hc := top_card (L:=m) hl
    unfold top at hc
    rw [← sum_filter,sum_const,hc,nsmul_eq_mul]
    field_simp
  · simp only [flat,Equiv.symm_apply_apply]
    by_cases hj : j.val < l
    · have : i.val < l := lt_of_le_of_lt hij hj
      simp [hj,this]
    · rw [if_neg hj]; split <;> positivity

def reach (h o : ℕ) (a : Fin L) (G : Perm (Fin L)) : ℕ :=
  if (G.symm a).val < h then (G.symm a).val + 1 else h + o

def worth (hh : h ≤ L) (a : Fin L) (G : Perm (Fin L)) : Fin (L+o) → ℝ :=
  flat (ballot hh G) (reach h o a G)

theorem worth_agrees (h0 : 0 < h) (hh : h ≤ L) (a : Fin L) (G : Perm (Fin L)) :
    agrees (ballot (o:=o) hh G) (worth hh a G) := by
  refine flat_agrees _ ?_ ?_ <;> unfold reach <;> split <;> omega

theorem worth_nonneg (hh : h ≤ L) (a : Fin L) (G : Perm (Fin L)) (c : Fin (L+o)) :
    0 ≤ worth hh a G c := by unfold worth flat; split <;> positivity

theorem worth_a (hh : h ≤ L) (a : Fin L) (G : Perm (Fin L)) :
    worth hh a G (poolName o a) = ∑ i ∈ top L h, (1/((i.val:ℝ)+1)) * if G i = a then 1 else 0 := by
  have he (i : Fin L) : G i = a ↔ i = G.symm a := (Equiv.eq_symm_apply _).symm
  simp only [he,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq']
  unfold worth flat reach
  rw [pool_rank]
  by_cases hi : (G.symm a).val < h
  · simp [hi,top]
  · simp only [hi,if_false,top,mem_filter,mem_univ,true_and]
    rw [if_neg (by omega)]

theorem worth_out (hh : h ≤ L) (a : Fin L) (G : Perm (Fin L)) (t : Fin o) :
    worth hh a G (outName L t) ≤ 1/((h+o : ℕ):ℝ) := by
  unfold worth flat reach
  rw [out_rank]
  by_cases ha : (G.symm a).val < h
  · rw [if_pos ha,if_neg (by omega)]
    positivity
  · rw [if_neg ha]
    split
    · exact le_rfl
    · positivity

/-- Another pool name at place i earns at most 1/i on a ballot with a on top, and
otherwise at most an equal share of the unit. -/
theorem worth_pool (hh : h ≤ L) (a : Fin L) (G : Perm (Fin L)) (c : Fin L) :
    worth hh a G (poolName o c) ≤ ∑ i ∈ top L h, (if G i = c then 1 else 0) *
      if (G.symm a).val < h then 1/((i.val:ℝ)+1) else 1/((h+o : ℕ):ℝ) := by
  have he (i : Fin L) : G i = c ↔ i = G.symm c := (Equiv.eq_symm_apply _).symm
  simp only [he,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq']
  unfold worth flat reach
  rw [pool_rank]
  by_cases hi : (G.symm c).val < h
  · have ht : G.symm c ∈ top L h := mem_filter.mpr ⟨mem_univ _,hi⟩
    rw [if_pos hi,if_pos ht]
    by_cases ha : (G.symm a).val < h
    · simp only [ha,if_true]
      split
      · rename_i hlt
        refine one_div_le_one_div_of_le (by positivity) ?_
        exact_mod_cast hlt
      · positivity
    · simp only [ha,if_false]
      split
      · exact le_rfl
      · positivity
  · have ht : G.symm c ∉ top L h := fun e => hi (mem_filter.mp e).2
    rw [if_neg hi,if_neg ht]
    by_cases ha : (G.symm a).val < h
    · rw [if_pos ha,if_neg (by omega)]
    · rw [if_neg ha,if_neg (by omega)]

/-- Mean utility of a candidate when a is distinguished in A. -/
def meanWorth (p : ℝ) (hh : h ≤ L) (A : Finset (Fin L)) (a : Fin L) (c : Fin (L+o)) : ℝ :=
  ∑ G, rowLaw p h A a G * worth hh a G c

variable (hs : Sizes L K h p) {A : Finset (Fin L)} (hA : A.card = K) {a : Fin L} (ha : a ∈ A)

theorem Sizes.le (hs : Sizes L K h p) : h ≤ L := by have := hs.room; omega

theorem top_sum (hh : h ≤ L) : ∑ i ∈ top L h, 1/((i.val:ℝ)+1) = H h := by
  unfold H
  rw [← Fin.sum_univ_eq_sum_range]
  unfold top
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · subst h0; simp
  refine sum_nbij' (fun i => ⟨i.val % h,Nat.mod_lt _ h0⟩)
    (fun i => ⟨i.val,i.isLt.trans_le hh⟩) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro i _; simp
  · intro i hi
    ext; exact Nat.mod_eq_of_lt (mem_filter.mp hi).2
  · intro i _
    ext; exact Nat.mod_eq_of_lt i.isLt
  · intro i hi
    simp [Nat.mod_eq_of_lt (mem_filter.mp hi).2]

include hA ha in
theorem mean_a : meanWorth (o:=o) p hs.le A a (poolName o a) = p/h * H h := by
  unfold meanWorth
  simp only [worth_a,mul_sum]
  rw [sum_comm]
  have h1 : ∀ i ∈ top L h, (∑ G, rowLaw p h A a G * ((1/((i.val:ℝ)+1)) *
      if G i = a then 1 else 0)) = p/h * (1/((i.val:ℝ)+1)) := by
    intro i hi
    rw [← chance_a hs hA ha (mem_filter.mp hi).2,sum_mul]
    exact sum_congr rfl fun G _ => by ring
  rw [sum_congr rfl h1,← mul_sum,top_sum hs.le]

include hs hA ha in
theorem mean_out (t : Fin o) :
    meanWorth p hs.le A a (outName L t) ≤ 1/((h+o : ℕ):ℝ) := by
  unfold meanWorth
  calc _ ≤ ∑ G, rowLaw p h A a G * (1/((h+o : ℕ):ℝ)) := sum_le_sum fun G _ =>
        mul_le_mul_of_nonneg_left (worth_out _ _ _ _) (rowLaw_nonneg hs.p0 hs.p1 _ _ _ _)
    _ = _ := by rw [← sum_mul,rowLaw_total hs hA ha,one_mul]

/-- Largest mean utility of another name in the pool. -/
def crumb (L K h o : ℕ) (p : ℝ) : ℝ :=
  h/(((K:ℝ)-1)*(h+o : ℕ)) + H h*p/((L:ℝ)-K)

include hA ha in
theorem mean_pool {c : Fin L} (hca : c ≠ a) :
    meanWorth (o:=o) p hs.le A a (poolName o c) ≤ crumb L K h o p := by
  have hp1 := hs.pos
  have hp2 := hs.small
  have hp3 := hs.room
  have hK1 : (0:ℝ) < (K:ℝ)-1 := by
    have : (2:ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
    linarith
  have hKL : (0:ℝ) < (L:ℝ)-K := by
    have : (K:ℝ)+1 ≤ L := by exact_mod_cast (by omega : K+1 ≤ L)
    linarith
  have hho : (0:ℝ) < ((h+o:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hq : 0 ≤ 1-p := by linarith [hs.p1]
  have hln := rowLaw_nonneg hs.p0 hs.p1 h A a
  let w (i : Fin L) : ℝ := if c ∈ A then 1/((h+o:ℕ):ℝ) else 1/((i.val:ℝ)+1)
  have hw (i) : 0 ≤ w i := by unfold w; split <;> positivity
  have hstep (G : Perm (Fin L)) : rowLaw p h A a G * worth hs.le a G (poolName o c) ≤
      ∑ i ∈ top L h, (rowLaw p h A a G * if G i = c then 1 else 0) * w i := by
    have h1 := mul_le_mul_of_nonneg_left (worth_pool (o:=o) hs.le a G c) (hln G)
    refine h1.trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hih := (mem_filter.mp hi).2
    rw [mul_assoc]
    by_cases hG : G i = c
    · by_cases hc : c ∈ A
      · by_cases hz : (G.symm a).val < h
        · have : rowLaw p h A a G = 0 := by
            unfold rowLaw
            rw [if_neg,if_neg,add_zero]
            · intro hm
              obtain ⟨j,hj,hja,hr⟩ := (mem_filter.mp hm).2
              exact hr i hih (fun e => hca (by rw [← hG,e,hja])) (hG ▸ hc)
            · intro hm
              have := (mem_filter.mp hm).2 _ hz
              rw [G.apply_symm_apply] at this
              exact notMem_erase _ _ this
          rw [this,zero_mul,zero_mul]
        · refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (hln G)
          simp [hz,w,hc]
      · refine mul_le_mul_of_nonneg_left ?_ (hln G)
        have hle : 1/((h+o:ℕ):ℝ) ≤ 1/((i.val:ℝ)+1) := by
          refine one_div_le_one_div_of_le (by positivity) ?_
          exact_mod_cast (by omega : i.val+1 ≤ h+o)
        simp only [hG,if_true,one_mul,w,hc,if_false]
        split
        · exact le_rfl
        · exact hle
    · simp [hG]
  unfold meanWorth
  calc _ ≤ ∑ G, ∑ i ∈ top L h, (rowLaw p h A a G * if G i = c then 1 else 0) * w i :=
        sum_le_sum fun G _ => hstep G
    _ = ∑ i ∈ top L h, (∑ G, rowLaw p h A a G * if G i = c then 1 else 0) * w i := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => (sum_mul _ _ _).symm
    _ ≤ ∑ i ∈ top L h, (if c ∈ A then (1-p)/((K:ℝ)-1) else p/((L:ℝ)-K)) * w i :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (chance_other hs hA ha (mem_filter.mp hi).2 hca) (hw i)
    _ ≤ _ := by
        rw [← mul_sum]
        unfold crumb w
        have hp0 := hs.p0
        have hH : 0 ≤ H h := sum_nonneg fun i _ => by positivity
        by_cases hc : c ∈ A
        · simp only [hc,if_true]
          rw [sum_const,top_card hs.le,nsmul_eq_mul]
          have e1 : (1-p)/((K:ℝ)-1)*(h*(1/((h+o:ℕ):ℝ))) ≤ h/(((K:ℝ)-1)*(h+o : ℕ)) := by
            rw [mul_one_div,div_mul_div_comm]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith [(Nat.cast_nonneg h : (0:ℝ) ≤ h)]
          have e2 : 0 ≤ H h*p/((L:ℝ)-K) := by positivity
          linarith
        · simp only [hc,if_false]
          rw [top_sum hs.le]
          have e1 : 0 ≤ h/(((K:ℝ)-1)*(h+o : ℕ)) := by positivity
          have e2 : p/((L:ℝ)-K)*H h = H h*p/((L:ℝ)-K) := by ring
          linarith

theorem law_rational {q : ℚ} (h : ℕ) (A : Finset (Fin L)) (a : Fin L) (G : Perm (Fin L)) :
    ∃ r : ℚ, (r:ℝ) = rowLaw (q:ℝ) h A a G := by
  refine ⟨(if G ∈ onlyIn h (A.erase a) then (1-q)/(onlyIn h (A.erase a)).card else 0) +
    if G ∈ markedIn h A a then q/(markedIn h A a).card else 0,?_⟩
  unfold rowLaw
  push_cast
  congr 1 <;> split <;> simp

#print axioms JointRanks.Rare.worth_agrees
#print axioms JointRanks.Rare.mean_a
#print axioms JointRanks.Rare.mean_pool
end JointRanks.Rare
