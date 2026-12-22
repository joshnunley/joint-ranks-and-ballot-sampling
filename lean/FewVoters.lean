import SizeElection
import TableCost

/-! Electorates with at most about √m voters. The favorite of a random voter has factor n. No
rule has a factor below n(m-n+1)/m when n(n-1) ≤ m. A rule that also uses the lower ranks has
a factor strictly below n. -/
noncomputable section
namespace JointRanks.Size
open Finset Equiv JointRanks.Reading
variable {m n : ℕ}

/-- The ballot with favorite j, then the names from n on, then the other names below n. -/
def leader [NeZero m] (hn : n ≤ m) (j : Fin n) : Ballot m :=
  (Equiv.addRight (Fin.ofNat m (n-1))).trans (swap (Fin.ofNat m (n-1)) (Fin.castLE hn j))

theorem leader_symm [NeZero m] (hn : n ≤ m) (j : Fin n) (c : Fin m) :
    (((leader hn j).symm c).val = if c = Fin.castLE hn j then 0 else if n ≤ c.val then c.val-(n-1)
      else (leader hn j).symm c) ∧ ((leader hn j).symm c = 0 ↔ c = Fin.castLE hn j) ∧
      (c ≠ Fin.castLE hn j → c.val < n → m-n+1 ≤ ((leader hn j).symm c).val) := by
  have hj := j.isLt
  have hm : 0 < m := NeZero.pos m
  have hk : (Fin.ofNat m (n-1)).val = n-1 := Nat.mod_eq_of_lt (by omega)
  have h0 (c) : (leader hn j).symm c =
      swap (Fin.ofNat m (n-1)) (Fin.castLE hn j) c - Fin.ofNat m (n-1) := by
    simp [leader,sub_eq_add_neg]
  have hsub (x : Fin m) : (x - Fin.ofNat m (n-1)).val =
      if n-1 ≤ x.val then x.val-(n-1) else x.val+m-(n-1) := by
    have hx := x.isLt
    rw [Fin.sub_def]
    simp only [hk]
    split
    · rw [show m-(n-1)+x.val = m+(x.val-(n-1)) by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hs1 : (leader hn j).symm (Fin.castLE hn j) = 0 := by
    rw [h0,swap_apply_right,sub_self]
  have hs2 : (leader hn j).symm c = 0 ↔ c = Fin.castLE hn j := by
    rw [← hs1]; exact (leader hn j).symm.injective.eq_iff
  refine ⟨?_,hs2,fun h1 h2 => ?_⟩
  · split
    · rename_i h; rw [h,hs1]; rfl
    · split
      · rename_i h1 h2
        rw [h0,swap_apply_of_ne_of_ne (fun h => by rw [h,hk] at h2; omega) h1,hsub,if_pos (by omega)]
      · rfl
  · rw [h0,hsub]
    by_cases h3 : c = Fin.ofNat m (n-1)
    · have h4 : j.val ≠ n-1 := fun h => h1 (h3.trans (Fin.ext (hk.trans h.symm)))
      rw [h3,swap_apply_left,if_neg (by simp only [Fin.val_castLE]; omega)]
      simp only [Fin.val_castLE]; omega
    · have h4 : c.val ≠ n-1 := fun h => h3 (Fin.ext (h.trans hk.symm))
      rw [swap_apply_of_ne_of_ne h3 h1,if_neg (by omega)]
      omega

theorem even_first [NeZero m] (hn : n ≤ m) (j : Fin n) (c : Fin m) :
    even 1 (leader hn j) c = if c = Fin.castLE hn j then 1 else 0 := by
  unfold even
  have h := (leader_symm hn j c).2.1
  have h1 : ((leader hn j).symm c).val < 1 ↔ c = Fin.castLE hn j := by
    rw [← h,Nat.lt_one_iff,Fin.ext_iff]; rfl
  simp only [h1,Nat.cast_one,div_one]

theorem even_wide [NeZero m] (hn : n ≤ m) (j : Fin n) (c : Fin m) :
    even (m-n+1) (leader hn j) c =
      if c = Fin.castLE hn j ∨ n ≤ c.val then 1/((m-n+1:ℕ):ℝ) else 0 := by
  unfold even
  obtain ⟨h1,_,h3⟩ := leader_symm hn j c
  have h : ((leader hn j).symm c).val < m-n+1 ↔ c = Fin.castLE hn j ∨ n ≤ c.val := by
    have hc := c.isLt
    by_cases h4 : c = Fin.castLE hn j
    · rw [if_pos h4] at h1; simp only [h4,true_or,iff_true]; rw [← h4,h1]; omega
    · by_cases h5 : n ≤ c.val
      · rw [if_neg h4,if_pos h5] at h1; simp only [h5,or_true,iff_true]; rw [h1]; omega
      · have := h3 h4 (not_le.mp h5)
        simp only [h4,h5,or_self,iff_false]; omega
  simp only [h]

/-- No rule has a factor below n(m-n+1)/m, whatever totals it sees. -/
theorem few_lower (hn : 0 < n) (hnm : n ≤ m) (h : n*(n-1) ≤ m) (K : Set (Ballot m → ℤ)) :
    (n:ℝ)*(m-n+1)/m ≤ sizedCost K n := by
  have hm : 0 < m := by omega
  have : NeZero m := ⟨hm.ne'⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n:ℝ) ≤ m := Nat.cast_le.mpr hnm
  have hk : ((m-n+1:ℕ):ℝ) = m-n+1 := by push_cast [Nat.cast_sub hnm]; ring
  have hk0 : (0:ℝ) < m-n+1 := by linarith
  have hh : (n:ℝ)*(n-1) ≤ m := by
    have : ((n*(n-1):ℕ):ℝ) ≤ m := Nat.cast_le.mpr h
    rwa [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_one] at this
  refine le_csInf ⟨_,sized_nonempty hm hn K⟩ fun F hF => ?_
  let u (θ j : Fin n) : Fin m → ℝ := if θ = j then even 1 (leader hnm j) else
    even (m-n+1) (leader hnm j)
  have hu (θ j) : agrees (leader hnm j) (u θ j) := by
    unfold u; split
    · exact even_agrees one_pos hm _
    · exact even_agrees (Nat.succ_pos _) (by omega) _
  have hcol (c : Fin m) : ∑ θ, (1:ℝ)*∑ j, u θ j c ≤ m/(m-n+1) := by
    simp only [one_mul]
    rw [sum_comm]
    have h1 (j : Fin n) : ∑ θ, u θ j c =
        even 1 (leader hnm j) c + (n-1)*even (m-n+1) (leader hnm j) c := by
      rw [← add_sum_erase _ _ (mem_univ j)]
      refine congrArg₂ (·+·) (by simp only [u,if_true]) ?_
      rw [sum_congr rfl fun θ hθ => (show u θ j c = even (m-n+1) (leader hnm j) c by
        simp only [u,if_neg (ne_of_mem_erase hθ)]),sum_const,card_erase_of_mem (mem_univ _),
        card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_sub hn,Nat.cast_one]
    simp only [h1,even_first,even_wide,hk]
    rw [sum_add_distrib,← mul_sum]
    by_cases hc : n ≤ c.val
    · have h2 (j : Fin n) : c ≠ Fin.castLE hnm j := fun e => by
        have := congrArg Fin.val e; have := j.isLt; simp at *; omega
      simp only [h2,hc,if_false,or_true,if_true,sum_const_zero,zero_add,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul]
      rw [mul_one_div,mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) hk0.le
    · have h2 (j : Fin n) : c = Fin.castLE hnm j ↔ ⟨c.val,not_le.mp hc⟩ = j := by
        rw [Fin.ext_iff,Fin.ext_iff]; rfl
      simp only [h2,hc,or_false,sum_ite_eq,mem_univ,if_true]
      rw [mul_one_div,← sub_nonneg]
      refine le_of_eq ?_
      field_simp; ring
  have key := sized_columns (by simp : Fintype.card (Fin n) = n) (P:=fun _ j => leader hnm j)
    (u:=u) hu (fun _ _ _ _ => rfl) (fun θ => Fin.castLE hnm θ) (z:=fun _ => 1)
    (fun _ => zero_le_one) hcol hF
  have h3 : (n:ℝ) ≤ ∑ θ, (1:ℝ)*∑ j, u θ j (Fin.castLE hnm θ) := by
    have h4 (θ : Fin n) : (1:ℝ) ≤ 1*∑ j, u θ j (Fin.castLE hnm θ) := by
      rw [one_mul]
      refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => (hu θ j).1 _) (mem_univ θ))
      simp only [u,if_true,even_first]
    calc (n:ℝ) = ∑ _θ : Fin n, (1:ℝ) := by simp
      _ ≤ _ := sum_le_sum fun θ _ => h4 θ
  have h5 := h3.trans key
  rw [mul_div_assoc',le_div_iff₀ hk0] at h5
  rwa [div_le_iff₀ hm']

/-- Mean over one ballot of geometric weights of the ranks. -/
def climb (ρ : ℝ) (B : Ballot m) (w : Fin m → ℝ) : ℝ := ∑ c, ρ^((B.symm c).val) * w c

/-- The names above a and the favorite give almost the full weight times the utility of a. -/
theorem climb_own [NeZero m] {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1/2) {B : Ballot m} {w : Fin m → ℝ}
    (hw : agrees B w) (a : Fin m) :
    (∑ p : Fin m, ρ^p.val)*w a - 2*ρ*ρ^((B.symm a).val)*w a + (w (B 0) - w a) ≤ climb ρ B w := by
  set r := B.symm a with hr
  have ha : w a = w (B r) := by rw [hr,Equiv.apply_symm_apply]
  have hwa : 0 ≤ w a := hw.1 a
  have h2 : climb ρ B w = ∑ p : Fin m, ρ^p.val*w (B p) := by
    unfold climb
    rw [← Equiv.sum_comp B]
    simp only [Equiv.symm_apply_apply]
  have h3 (p : Fin m) : (ρ^p.val - if r.val+1 ≤ p.val then ρ^p.val else 0)*w a +
      (if p = 0 then w (B 0)-w a else 0) ≤ ρ^p.val*w (B p) := by
    have hp : 0 ≤ ρ^p.val := pow_nonneg h0 _
    by_cases h4 : r.val+1 ≤ p.val
    · have h5 : p ≠ 0 := fun h => by rw [h] at h4; simp at h4
      rw [if_pos h4,if_neg h5,sub_self,zero_mul,add_zero]
      exact mul_nonneg hp (hw.1 _)
    · have h5 : w a ≤ w (B p) := by
        rw [ha]; exact hw.2.2 p r (Fin.le_def.mpr (by omega))
      rw [if_neg h4,sub_zero]
      split
      · rename_i h6; subst h6; simp
      · rw [add_zero]; exact mul_le_mul_of_nonneg_left h5 hp
  have h4 := sum_le_sum fun p (_ : p ∈ (univ : Finset (Fin m))) => h3 p
  rw [← h2,sum_add_distrib,sum_ite_eq' univ (0 : Fin m),if_pos (mem_univ _),← sum_mul,
    sum_sub_distrib] at h4
  have h5 : ∑ p : Fin m, (if r.val+1 ≤ p.val then ρ^p.val else 0) ≤ 2*ρ*ρ^r.val := by
    rw [Fin.sum_univ_eq_sum_range (fun p => if r.val+1 ≤ p then ρ^p else 0) m,← sum_filter]
    have h6 : (range m).filter (fun p => r.val+1 ≤ p) = Ico (r.val+1) m := by
      ext p; simp only [mem_filter,mem_range,mem_Ico]; omega
    rw [h6]
    rw [sum_Ico_eq_sum_range]
    simp only [pow_add,← mul_sum]
    have h7 := mul_neg_geom_sum ρ (m-(r.val+1))
    have h8 : 0 ≤ ρ^(m-(r.val+1)) := pow_nonneg h0 _
    have h9 : 0 ≤ ∑ i ∈ range (m-(r.val+1)), ρ^i := sum_nonneg fun i _ => pow_nonneg h0 _
    have h10 : ∑ i ∈ range (m-(r.val+1)), ρ^i ≤ 2 := by nlinarith
    calc _ ≤ ρ^r.val*ρ^1*2 := mul_le_mul_of_nonneg_left h10 (by positivity)
      _ = _ := by ring
  have h7 := mul_le_mul_of_nonneg_right h5 hwa
  linarith

theorem top_share [NeZero m] {B : Ballot m} {w : Fin m → ℝ} (hw : agrees B w) : 1/(m:ℝ) ≤ w (B 0) := by
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rw [div_le_iff₀ hm]
  calc (1:ℝ) = ∑ p, w (B p) := by rw [Equiv.sum_comp B]; exact hw.2.1.symm
    _ ≤ ∑ _p : Fin m, w (B 0) := sum_le_sum fun p _ => hw.2.2 0 p (Fin.zero_le _)
    _ = _ := by simp [mul_comm]

/-- The weights summed over all pairs of ballots beat the utility of a by a fixed amount. -/
theorem climb_total [NeZero m] (hn : 2 ≤ n) {P : Fin n → Ballot m} {u : Fin n → Fin m → ℝ}
    (hu : ∀ i, agrees (P i) (u i)) (a : Fin m) {ρ : ℝ} (hρ : ρ = 1/(8*m)) :
    (∑ p : Fin m, ρ^p.val)*∑ j, u j a + ρ^m/(4*m) ≤ ∑ j, ∑ i, climb ρ (P i) (u j) := by
  have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
  have hm0 : (0:ℝ) < m := by linarith
  have h0 : 0 < ρ := by rw [hρ]; positivity
  have h1 : ρ ≤ 1/8 := by rw [hρ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨j₀,_,hj⟩ := exists_min_image univ (fun j => ((P j).symm a).val) univ_nonempty
  set r := ((P j₀).symm a).val with hr
  have hrm : r < m := ((P j₀).symm a).isLt
  have hpr : 0 < ρ^r := pow_pos h0 r
  have hpr1 : ρ^r ≤ 1 := pow_le_one₀ h0.le (by linarith)
  have hterm (i j c) : 0 ≤ ρ^(((P i).symm c).val)*u j c := mul_nonneg (pow_nonneg h0.le _) ((hu j).1 _)
  have hc0 (i j) : 0 ≤ climb ρ (P i) (u j) := sum_nonneg fun c _ => hterm i j c
  have h2 (j) : (∑ p : Fin m, ρ^p.val)*u j a + (if j = j₀ then -(ρ^r/(4*m)) else ρ^r/(2*m)) ≤
      ∑ i, climb ρ (P i) (u j) := by
    have h3 := climb_own h0.le (by linarith) (hu j) a
    have hx0 := (hu j).1 a
    have hx : u j a ≤ u j (P j 0) := by
      have := (hu j).2.2 0 ((P j).symm a) (Fin.zero_le _)
      rwa [Equiv.apply_symm_apply] at this
    have hx1 : u j a ≤ 1 := by
      rw [← (hu j).2.1]; exact single_le_sum (fun c _ => (hu j).1 c) (mem_univ a)
    split
    · rename_i h; subst h
      refine le_trans ?_ (single_le_sum (fun i _ => hc0 i j) (mem_univ j))
      have h4 : 2*ρ*ρ^r*u j a ≤ ρ^r/(4*m) := by
        have : 2*ρ*ρ^r = ρ^r/(4*m) := by rw [hρ]; field_simp; norm_num
        rw [this]; exact mul_le_of_le_one_right (by positivity) hx1
      linarith
    · rename_i h
      have h4 : climb ρ (P j) (u j) + climb ρ (P j₀) (u j) ≤ ∑ i, climb ρ (P i) (u j) := by
        rw [← sum_pair (f:=fun i => climb ρ (P i) (u j)) h]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hc0 i j
      have h5 : ρ^r*u j a ≤ climb ρ (P j₀) (u j) :=
        single_le_sum (f:=fun c => ρ^(((P j₀).symm c).val)*u j c) (fun c _ => hterm j₀ j c) (mem_univ a)
      have h6 : ρ^(((P j).symm a).val) ≤ ρ^r := pow_le_pow_of_le_one h0.le (by linarith) (hj j (mem_univ _))
      have h7 : 2*ρ*ρ^(((P j).symm a).val)*u j a ≤ 1/2*(ρ^r*u j a) := by
        have h8 : ρ^(((P j).symm a).val)*u j a ≤ ρ^r*u j a := mul_le_mul_of_nonneg_right h6 hx0
        have h9 : 0 ≤ ρ^(((P j).symm a).val)*u j a := by positivity
        nlinarith
      have h8 := top_share (hu j)
      have h9 : ρ^r/(2*m) ≤ 1/2*(ρ^r*u j (P j 0)) := by
        have := mul_le_mul_of_nonneg_left h8 hpr.le
        calc ρ^r/(2*m) = 1/2*(ρ^r*(1/m)) := by field_simp
          _ ≤ _ := by linarith
      have h10 : ρ^r*(u j (P j 0)-u j a) ≤ u j (P j 0)-u j a :=
        mul_le_of_le_one_left (by linarith) hpr1
      have h11 : 0 ≤ ρ^r*(u j (P j 0)-u j a) := mul_nonneg hpr.le (by linarith)
      linarith
  have h3 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin n))) => h2 j
  rw [sum_add_distrib,← mul_sum,← add_sum_erase _ (fun j => if j = j₀ then -(ρ^r/(4*m)) else ρ^r/(2*m))
    (mem_univ j₀),if_pos rfl,
    sum_congr rfl fun j hj => (if_neg (ne_of_mem_erase hj) :
      (if j = j₀ then -(ρ^r/(4*m)) else ρ^r/(2*m)) = ρ^r/(2*m)),
    sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,nsmul_eq_mul] at h3
  have h4 : ρ^r/(2*m) ≤ ((n-1:ℕ):ℝ)*(ρ^r/(2*m)) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ n-1 by omega))
  have h5 : ρ^m/(4*m) ≤ ρ^r/(4*m) :=
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one h0.le (by linarith) hrm.le) (by positivity)
  have h6 : ρ^r/(2*m) = ρ^r/(4*m)+ρ^r/(4*m) := by field_simp; norm_num
  linarith

/-- With two or more voters some rule that sees the positions has a factor below n. -/
theorem few_strict (hn : 2 ≤ n) {d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) {K : Set (Ballot m → ℤ)}
    (hK : tableStats m d ⊆ K) : sizedCost K n < n := by
  classical
  have hm : 0 < m := by omega
  have : NeZero m := ⟨hm.ne'⟩
  have hm0 : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨ρ,hρ⟩ : ∃ ρ : ℝ, ρ = 1/(8*m) := ⟨_,rfl⟩
  have h0 : 0 < ρ := by rw [hρ]; positivity
  set s := ∑ p : Fin m, ρ^p.val with hs
  have hs0 : 0 < s := sum_pos (fun p _ => pow_pos h0 _) ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨δ,hδ⟩ : ∃ δ : ℝ, δ = ρ^m/(4*m) := ⟨_,rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  let q (P : Fin n → Ballot m) (c : Fin m) : ℝ := (∑ i, ρ^((P i).symm c).val)/(n*s)
  have hF : n*(s/(s+δ/n)) ∈ sizedFactors K n := by
    refine ⟨by positivity,q,fun P => ⟨fun c => by positivity,?_⟩,fun P Q hPQ => ?_,fun P u hu a => ?_⟩
    · rw [← sum_div,sum_comm]
      have h1 (i : Fin n) : ∑ c, ρ^((P i).symm c).val = s :=
        Equiv.sum_comp (P i).symm fun p : Fin m => ρ^p.val
      simp only [h1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact div_self (by positivity)
    · funext c
      change _/_ = _/_
      congr 1
      have h1 (P : Fin n → Ballot m) : ∑ i, ρ^((P i).symm c).val =
          ∑ p : Fin m, ((univ.filter fun i => JointRanks.Rare.matches_ {(p,c)} (P i)).card:ℝ)*ρ^p.val := by
        have h2 (i : Fin n) : ρ^((P i).symm c).val =
            ∑ p : Fin m, if JointRanks.Rare.matches_ {(p,c)} (P i) then ρ^p.val else 0 := by
          have h3 (p : Fin m) : JointRanks.Rare.matches_ {(p,c)} (P i) ↔ p = (P i).symm c := by
            simp [JointRanks.Rare.matches_,Equiv.eq_symm_apply]
          simp only [h3,sum_ite_eq',mem_univ,if_true]
        simp only [h2]
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter,sum_const,nsmul_eq_mul]
      rw [h1,h1]
      refine sum_congr rfl fun p _ => ?_
      rw [seen_same hdm (fun κ hκ => hPQ κ (hK hκ)) (E:={(p,c)})
        ((card_image_le.trans (card_singleton _).le).trans hd)]
    · have h1 := climb_total hn hu a hρ
      rw [← hs,← hδ] at h1
      have h2 : ∑ c, q P c*welfare u c = (∑ j, ∑ i, climb ρ (P i) (u j))/(n*s)/n := by
        unfold welfare climb
        simp only [q,mul_div_assoc']
        rw [← sum_div]
        congr 1
        rw [eq_div_iff (by positivity),sum_mul]
        have h3 (c : Fin m) : (∑ i, ρ^((P i).symm c).val)/(n*s)*(∑ j, u j c)*(n*s) =
            ∑ j, ∑ i, ρ^((P i).symm c).val*u j c := by
          rw [show (∑ i, ρ^((P i).symm c).val)/(n*s)*(∑ j, u j c)*(n*s) =
            (∑ i, ρ^((P i).symm c).val)*(∑ j, u j c) by field_simp,sum_mul_sum,sum_comm]
        simp only [h3]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_comm
      have h4 : ∑ j, u j a ≤ n := by
        calc _ ≤ ∑ _j : Fin n, (1:ℝ) := sum_le_sum fun j _ => by
              rw [← (hu j).2.1]; exact single_le_sum (fun c _ => (hu j).1 c) (mem_univ a)
          _ = _ := by simp
      have h5 : (s+δ/n)*∑ j, u j a ≤ ∑ j, ∑ i, climb ρ (P i) (u j) := by
        have h6 : δ/n*∑ j, u j a ≤ δ := by
          calc _ ≤ δ/n*n := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = δ := by field_simp
        linarith
      rw [h2]
      unfold welfare
      rw [show n*(s/(s+δ/n))*((∑ j, ∑ i, climb ρ (P i) (u j))/(n*s)/n) =
        (∑ j, ∑ i, climb ρ (P i) (u j))/(s+δ/n)/n by field_simp]
      refine div_le_div_of_nonneg_right ?_ hn0.le
      rw [le_div_iff₀ (by positivity)]
      linarith
  refine (csInf_le (sized_below _ _) hF).trans_lt ?_
  refine mul_lt_of_lt_one_right hn0 ?_
  rw [div_lt_one (by positivity)]
  have : 0 < δ/n := by positivity
  linarith

/-- The corrected first part of the theorem on small electorates. -/
theorem few_voters (hn : 2 ≤ n) (h : n*(n-1) ≤ m) {d : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m)
    {K : Set (Ballot m → ℤ)} (hK : tableStats m d ⊆ K) :
    (n:ℝ)*(m-n+1)/m ≤ sizedCost K n ∧ sizedCost K n < n :=
  ⟨few_lower (by omega) (le_trans (Nat.le_mul_of_pos_right n (by omega)) h) h K,few_strict hn hd hdm hK⟩

#print axioms JointRanks.Size.few_lower
#print axioms JointRanks.Size.few_strict
#print axioms JointRanks.Size.few_voters
end JointRanks.Size
