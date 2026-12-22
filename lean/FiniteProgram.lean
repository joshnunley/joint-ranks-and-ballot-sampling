import ProgramLists

/-! The finite linear program for lists of length at most r with amounts in multiples of 1/K.
A kind of list is the vector of its amounts. A kind of name says how often the name occurs at
each rank of each kind of list. The unknowns are the fraction of lists of each kind and the
number of names of each kind per list. -/
noncomputable section
namespace JointRanks.Templates
open Finset Real JointRanks.Reading JointRanks.Rankings
variable {k N r K : ℕ} {μ : ℝ}

/-- The amounts on a list, in units of 1/K. -/
abbrev Kind (r K : ℕ) := Fin r → Fin (r*K+1)
/-- The number of occurrences of a name at each rank of each kind of list. -/
abbrev Group (r K : ℕ) := Kind r K × Fin r → Fin (r*K+1)

def amount (t : Kind r K) (i : Fin r) : ℝ := ((t i).val:ℝ)/K

/-- The name has load at most one. -/
def Valid (c : Group r K) : Prop := ∑ e, ((c e).val:ℝ)*later (amount e.1) e.2 ≤ 1

/-- The largest amount at an occurrence, in units of 1/K. -/
def price (c : Group r K) : ℕ := univ.sup fun e => if (c e).val = 0 then 0 else (e.1 e.2).val

/-- The constraints of the finite linear program. -/
structure Feasible (μ : ℝ) (p : Kind r K → ℝ) (x : Group r K → ℝ) : Prop where
  lists : ∀ t, 0 ≤ p t
  names : ∀ c, 0 ≤ x c
  total : ∑ t, p t = 1
  valid : ∀ c, ¬ Valid c → x c = 0
  supply : ∀ e : Kind r K × Fin r, 0 < later (amount e.1) e.2 → ∑ c, x c*((c e).val:ℝ) = p e.1
  budget : ∑ c, x c*((price c:ℝ)/K) ≤ μ

/-- The value of the finite linear program. -/
def program (r K : ℕ) (μ : ℝ) : ℝ := sSup {h | ∃ (p : Kind r K → ℝ) (x : Group r K → ℝ),
  Feasible μ p x ∧ h = ∑ t, p t*gain (amount t)}

theorem amount_nonneg (t : Kind r K) (i : Fin r) : 0 ≤ amount t i := by unfold amount; positivity

theorem price_ge (c : Group r K) (e : Kind r K × Fin r) (h : 0 < (c e).val) :
    (e.1 e.2).val ≤ price c := by
  refine le_trans (le_of_eq ?_) (le_sup (f:=fun e : Kind r K × Fin r =>
    if (c e).val = 0 then 0 else (e.1 e.2).val) (mem_univ e))
  simp [h.ne']

/-- A positive load is at least 1/(rK). -/
theorem later_least (hK : 0 < K) (t : Kind r K) (i : Fin r) (h : 0 < later (amount t) i) :
    1 ≤ (r*K:ℕ)*later (amount t) i := by
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨j,_,hj⟩ := exists_lt_of_sum_lt (s:=univ) (f:=fun _ : Fin r => (0:ℝ))
    (g:=fun j => if i ≤ j then amount t j/((j.val:ℝ)+1) else 0) (by simpa [later] using h)
  have hij : i ≤ j := by by_contra hn; simp [hn] at hj
  rw [if_pos hij] at hj
  have h0 : (0:ℝ) < (j.val:ℝ)+1 := by positivity
  have h1 : 1 ≤ (t j).val := by
    by_contra hn
    have : (t j).val = 0 := by omega
    simp [amount,this] at hj
  have h2 : amount t j/((j.val:ℝ)+1) ≤ later (amount t) i := by
    unfold later
    refine le_trans (by rw [if_pos hij]) (single_le_sum
      (f:=fun j : Fin r => if i ≤ j then amount t j/((j.val:ℝ)+1) else 0)
      (fun j _ => by split; exacts [div_nonneg (amount_nonneg t j) (by positivity),le_rfl])
      (mem_univ j))
  have h3 : (j.val:ℝ)+1 ≤ r := by exact_mod_cast j.2
  have h4 : (1:ℝ) ≤ (t j).val := by exact_mod_cast h1
  have h5 : (1:ℝ)/(r*K) ≤ amount t j/((j.val:ℝ)+1) := by
    unfold amount
    rw [div_div,div_le_div_iff₀ (mul_pos (h0.trans_le h3) hK') (by positivity)]
    calc 1*((K:ℝ)*((j.val:ℝ)+1)) ≤ (t j).val*(K*r) := by gcongr
      _ = _ := by ring
  have h6 : (0:ℝ) < r*K := mul_pos (h0.trans_le h3) hK'
  have h7 := h5.trans h2
  rw [div_le_iff₀ h6] at h7
  push_cast
  linarith

theorem sum_kinds {V T : Type} [Fintype V] [Fintype T] [DecidableEq T] (κ : V → T) (F : T → ℝ) :
    ∑ t, ((univ.filter fun v => κ v = t).card:ℝ)*F t = ∑ v, F (κ v) := by
  simp only [card_eq_sum_ones,Nat.cast_sum,sum_mul,sum_filter]
  rw [sum_comm]
  simp

/-- Every collection of short lists with coarse amounts gives a solution of the program. -/
theorem coarse_feasible (hK : 0 < K) {h : ℝ} (hh : h ∈ coarse r K μ) :
    ∃ (p : Kind r K → ℝ) (x : Group r K → ℝ), Feasible μ p x ∧ h = ∑ t, p t*gain (amount t) := by
  classical
  obtain ⟨k,N,P,z,s,hN,hfit,hr,hc,rfl⟩ := hh
  have hN' : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  choose c hc using hc
  have hb (v) (i : Fin k) (hi : i.val < r) : c v i ≤ r*K := by
    have h1 : s v i/((i.val:ℝ)+1) ≤ 1 := (single_le_sum (f:=fun i => s v i/((i.val:ℝ)+1))
      (fun i _ => div_nonneg (hfit.low v i) (by positivity)) (mem_univ i)).trans (hfit.gain_one v)
    rw [div_le_one (by positivity),hc,div_le_iff₀ hK'] at h1
    have h2 : (i.val:ℝ)+1 ≤ r := by exact_mod_cast hi
    have h3 : (c v i:ℝ) ≤ r*K := h1.trans (by gcongr)
    exact_mod_cast h3
  let kind (v : Fin N) : Kind r K := fun j =>
    if h : j.val < k then ⟨c v ⟨j,h⟩,Nat.lt_succ_of_le (hb v ⟨j,h⟩ j.2)⟩ else 0
  have hkind (v) (j : ℕ) : pad (s v) j = pad (amount (kind v)) j := by
    by_cases hj : j < r
    · unfold pad
      rw [dif_pos hj]
      by_cases hk : j < k
      · rw [dif_pos hk,hc]; simp [amount,kind,hk]
      · rw [dif_neg hk]; simp [amount,kind,hk]
    · rw [pad_out (amount (kind v)) (not_lt.mp hj)]
      unfold pad; split
      · exact hr v _ (not_lt.mp hj)
      · rfl
  let occ (v : Fin N) (j : Fin r) (a : Fin k) : Prop := ∃ h : j.val < k, P v ⟨j,h⟩ = a
  let num (a : Fin k) (e : Kind r K × Fin r) : ℕ := if 0 < later (amount e.1) e.2 then
    (univ.filter fun v => kind v = e.1 ∧ occ v e.2 a).card else 0
  have hL (e : Kind r K × Fin r) : 0 ≤ later (amount e.1) e.2 := later_nonneg (amount_nonneg _) _
  have hnum (a) : ∑ e, (num a e:ℝ)*later (amount e.1) e.2 ≤ 1 := by
    refine le_trans ?_ (hfit.load a)
    calc ∑ e, (num a e:ℝ)*later (amount e.1) e.2
        ≤ ∑ e : Kind r K × Fin r, ∑ v, if kind v = e.1 ∧ occ v e.2 a then
            later (amount e.1) e.2 else 0 := by
          refine sum_le_sum fun e _ => ?_
          rw [← sum_filter,sum_const,nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hL e)
          simp only [num]
          split
          · exact le_rfl
          · exact_mod_cast Nat.zero_le _
      _ = ∑ v, ∑ j : Fin r, if occ v j a then later (amount (kind v)) j else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          rw [Fintype.sum_prod_type,sum_eq_single (kind v)]
          · simp
          · intro t _ ht
            exact sum_eq_zero fun j _ => if_neg fun h => ht h.1.symm
          · simp
      _ ≤ _ := by
          refine sum_le_sum fun v _ => ?_
          by_cases hj : ((P v).symm a).val < r
          · rw [sum_eq_single ⟨_,hj⟩]
            · split
              · exact (later_same (hkind v) rfl).ge
              · exact later_nonneg (hfit.low v) _
            · intro j _ hne
              refine if_neg fun ⟨h1,h2⟩ => hne (Fin.ext ?_)
              have h3 : (P v).symm a = ⟨j,h1⟩ := by rw [← h2,Equiv.symm_apply_apply]
              exact (congrArg Fin.val h3).symm
            · simp
          · refine le_trans (le_of_eq (sum_eq_zero fun j _ => if_neg fun ⟨h1,h2⟩ => hj ?_))
              (later_nonneg (hfit.low v) _)
            rw [← h2,Equiv.symm_apply_apply]
            exact j.2
  have hle (a) (e) : num a e ≤ r*K := by
    by_cases he : 0 < later (amount e.1) e.2
    · have h1 : (num a e:ℝ)*later (amount e.1) e.2 ≤ 1 := (single_le_sum
        (f:=fun e : Kind r K × Fin r => (num a e:ℝ)*later (amount e.1) e.2)
        (fun e _ => mul_nonneg (Nat.cast_nonneg _) (hL e)) (mem_univ e)).trans (hnum a)
      have h2 := later_least hK e.1 e.2 he
      have h3 : (num a e:ℝ)*later (amount e.1) e.2 ≤ (r*K:ℕ)*later (amount e.1) e.2 := h1.trans h2
      exact_mod_cast le_of_mul_le_mul_right h3 he
    · simp [num,he]
  let grp (a : Fin k) : Group r K := fun e => ⟨num a e,Nat.lt_succ_of_le (hle a e)⟩
  refine ⟨fun t => ((univ.filter fun v => kind v = t).card:ℝ)/N,
    fun g => ((univ.filter fun a => grp a = g).card:ℝ)/N,⟨fun t => by positivity,
      fun g => by positivity,?_,fun g hg => ?_,fun e he => ?_,?_⟩,?_⟩
  · have := sum_kinds kind fun _ => (1:ℝ)
    simp only [mul_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at this
    rw [← sum_div,this,div_self hN'.ne']
  · have : (univ.filter fun a => grp a = g) = ∅ := by
      refine filter_eq_empty_iff.mpr fun a _ ha => hg ?_
      rw [← ha]; exact hnum a
    simp [this]
  · have h1 := sum_kinds grp fun g => ((g e).val:ℝ)
    calc _ = (∑ g, ((univ.filter fun a => grp a = g).card:ℝ)*((g e).val:ℝ))/N := by
          rw [sum_div]; exact sum_congr rfl fun g _ => by ring
      _ = (∑ a, (num a e:ℝ))/N := by rw [h1]
      _ = _ := by
        congr 1
        simp only [num,if_pos he,card_eq_sum_ones,Nat.cast_sum,sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => ?_
        by_cases hv : kind v = e.1
        · have hj : e.2.val < k := by
            by_contra hn
            refine he.ne' (later_out fun j hj => ?_)
            rw [← hv,← hkind]
            exact pad_out _ ((not_lt.mp hn).trans hj)
          simp only [hv,true_and,if_true]
          rw [sum_eq_single (P v ⟨e.2.val,hj⟩)]
          · have : occ v e.2 (P v ⟨e.2.val,hj⟩) := ⟨hj,rfl⟩
            rw [if_pos this]
          · intro a _ ha
            have : ¬ occ v e.2 a := fun ⟨_,h⟩ => ha h.symm
            rw [if_neg this]; simp
          · simp
        · simp [hv]
  · have h1 := sum_kinds grp fun g => (price g:ℝ)/K
    calc _ = (∑ g, ((univ.filter fun a => grp a = g).card:ℝ)*((price g:ℝ)/K))/N := by
          rw [sum_div]; exact sum_congr rfl fun g _ => by ring
      _ = (∑ a, (price (grp a):ℝ)/K)/N := by rw [h1]
      _ ≤ (∑ a, z a)/N := by
        refine div_le_div_of_nonneg_right (sum_le_sum fun a _ => ?_) hN'.le
        have h2 : price (grp a) ≤ ⌊K*z a⌋₊ := by
          refine Finset.sup_le fun e _ => ?_
          split
          · exact Nat.zero_le _
          · rename_i hne
            have h3 : num a e ≠ 0 := hne
            have h4 : 0 < later (amount e.1) e.2 := by
              by_contra hn; exact h3 (by simp [num,hn])
            simp only [num,if_pos h4] at h3
            obtain ⟨v,hv⟩ := card_ne_zero.mp h3
            obtain ⟨hv1,hj,hv2⟩ := (mem_filter.mp hv).2
            refine Nat.le_floor ?_
            have h5 := hfit.high v ⟨e.2,hj⟩
            rw [hv2,hc,div_le_iff₀ hK'] at h5
            rw [← hv1]
            simpa [kind,hj,mul_comm] using h5
        rw [div_le_iff₀ hK',mul_comm]
        exact (Nat.cast_le.mpr h2).trans (Nat.floor_le (mul_nonneg hK'.le (hfit.cost a)))
      _ ≤ _ := by rw [div_le_iff₀ hN']; exact hfit.budget
  · have h1 := sum_kinds kind fun t => gain (amount t)
    calc _ = (∑ v, gain (amount (kind v)))/N := by
          congr 1; exact sum_congr rfl fun v _ => gain_same (hkind v)
      _ = _ := by
        rw [← h1,sum_div]; exact sum_congr rfl fun t _ => by ring

#print axioms JointRanks.Templates.coarse_feasible
end JointRanks.Templates
