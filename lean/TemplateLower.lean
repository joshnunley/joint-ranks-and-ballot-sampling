import Templates
import RuleDual
import Mathlib.Data.Fin.Tuple.Sort

/-! Elections made from copies of finite lists. Each copy has its own names. A voter ranks the
names of one list first, then all the fillers, then the names of the other copies. The same
ballots serve for every rival, so the bound holds for every kind of data. -/
noncomputable section
namespace JointRanks.Templates
open Finset Equiv JointRanks.Reading
variable {m n : ℕ} {K : Set (Ballot m → ℤ)}

/-- The lower bound for multiples of utilities on fixed ballots. -/
theorem sized_scaled {Θ J : Type} [Fintype Θ] [Nonempty Θ] [Fintype J] (hJ : Fintype.card J = n)
    {P : J → Ballot m} {z : Θ → ℝ} {w : Θ → J → Fin m → ℝ} (hz : ∀ θ, 0 ≤ z θ)
    (hw : ∀ θ j, Scaled (P j) (z θ) (w θ j)) (a : Θ → Fin m) {W F : ℝ}
    (hW : ∀ c, ∑ θ, ∑ j, w θ j c ≤ W) (hF : F ∈ sizedFactors K n) :
    ∑ θ, ∑ j, w θ j (a θ) ≤ F*W := by
  classical
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (a (Classical.arbitrary Θ)).isLt
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let u (θ : Θ) (j : J) (c : Fin m) : ℝ := if z θ = 0 then 1/m else w θ j c/z θ
  have hu (θ j c) : z θ*u θ j c = w θ j c := by
    simp only [u]
    split
    · rename_i h
      have h1 := hw θ j
      rw [h] at h1
      have h2 := (sum_eq_zero_iff_of_nonneg fun c _ => h1.low c).mp h1.sum c (mem_univ c)
      rw [h,zero_mul,h2]
    · rename_i h; exact mul_div_cancel₀ _ h
  have h := sized_columns (K:=K) hJ (P:=fun _ : Θ => P) (u:=u) (fun θ j => ?_) (fun _ _ _ _ => rfl)
    a hz (W:=W) (F:=F) (fun c => ?_) hF
  · simp only [mul_sum,hu] at h
    exact h
  · by_cases h : z θ = 0
    · simp only [u,if_pos h]
      exact ⟨fun _ => by positivity,by simp [hm'.ne'],fun _ _ _ => le_rfl⟩
    · simp only [u,if_neg h]
      refine ⟨fun c => div_nonneg ((hw θ j).low c) (hz θ),?_,fun i i' hi =>
        div_le_div_of_nonneg_right ((hw θ j).anti i i' hi) (hz θ)⟩
      rw [← sum_div,(hw θ j).sum,div_self h]
  · simp only [mul_sum,hu]
    exact hW c

/-- The same bound with names from any finite set, each ballot given by a key that may have
ties. Utilities must fall as the key grows. -/
theorem sized_keys {Θ J C : Type} [Fintype Θ] [Nonempty Θ] [Fintype J] [Fintype C]
    (hJ : Fintype.card J = n) (hC : Fintype.card C = m) (key : J → C → ℕ) {z : Θ → ℝ}
    {w : Θ → J → C → ℝ} (hz : ∀ θ, 0 ≤ z θ) (h0 : ∀ θ j c, 0 ≤ w θ j c)
    (hs : ∀ θ j, ∑ c, w θ j c = z θ) (ha : ∀ θ j c c', key j c ≤ key j c' → w θ j c' ≤ w θ j c)
    (a : Θ → C) {W F : ℝ} (hW : ∀ c, ∑ θ, ∑ j, w θ j c ≤ W) (hF : F ∈ sizedFactors K n) :
    ∑ θ, ∑ j, w θ j (a θ) ≤ F*W := by
  classical
  let e : Fin m ≃ C := (Fintype.equivFinOfCardEq hC).symm
  have h := sized_scaled (K:=K) hJ (P:=fun j => Tuple.sort (key j ∘ e)) (z:=z)
    (w:=fun θ j c => w θ j (e c)) hz (fun θ j => ⟨fun c => h0 _ _ _,?_,fun i i' hi => ?_⟩)
    (fun θ => e.symm (a θ)) (W:=W) (F:=F) (fun c => hW _) hF
  · simpa using h
  · rw [Equiv.sum_comp e fun c => w θ j c]; exact hs θ j
  · exact ha θ j _ _ (Tuple.monotone_sort (key j ∘ e) hi)

variable {k N : ℕ} {μ : ℝ} {P : Fin N → Ballot k} {z : Fin k → ℝ} {s : Fin N → Fin k → ℝ}

/-- The names: r copies of the k names, and f fillers. -/
abbrev Pool (r k f : ℕ) := (Fin r × Fin k) ⊕ Fin f
/-- The voters: r copies of the N lists, and e voters without a list. -/
abbrev Crowd (r N e : ℕ) := (Fin r × Fin N) ⊕ Fin e

def order (P : Fin N → Ballot k) {r f e : ℕ} : Crowd r N e → Pool r k f → ℕ
  | .inl (c,v), .inl (c',b) => if c' = c then ((P v).symm b).val else k+1
  | .inl _, .inr _ => k
  | .inr _, .inl _ => 1
  | .inr _, .inr _ => 0

/-- The amount that rival (c',b) uses on list v of copy c. -/
def part (P : Fin N → Ballot k) (s : Fin N → Fin k → ℝ) {r : ℕ} (c' : Fin r) (b : Fin k) (c : Fin r)
    (v : Fin N) : ℝ := if c' = c then s v ((P v).symm b) else 0

def cast (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ) {r f e : ℕ}
    (θ : Fin r × Fin k) : Crowd r N e → Pool r k f → ℝ
  | .inl (c,v), .inl (c',b) => if c' = c then
      (if (P v).symm b ≤ (P v).symm θ.2 then
        part P s θ.1 θ.2 c v/((((P v).symm θ.2).val:ℝ)+1) else 0)+
          (z θ.2-part P s θ.1 θ.2 c v)/((k:ℝ)+f) else 0
  | .inl (c,v), .inr _ => (z θ.2-part P s θ.1 θ.2 c v)/((k:ℝ)+f)
  | .inr _, .inl _ => 0
  | .inr _, .inr _ => z θ.2/f

section
variable {r f e : ℕ}

theorem Fits.part_low (h : Fits μ P z s) (c' : Fin r) (b : Fin k) (c : Fin r) (v : Fin N) :
    0 ≤ part P s c' b c v := by
  unfold part; split
  · exact h.low _ _
  · exact le_rfl

theorem Fits.part_high (h : Fits μ P z s) (c' : Fin r) (b : Fin k) (c : Fin r) (v : Fin N) :
    part P s c' b c v ≤ z b := by
  unfold part; split
  · have := h.high v ((P v).symm b); rwa [Equiv.apply_symm_apply] at this
  · exact h.cost b

theorem Fits.cast_low (h : Fits μ P z s) (θ : Fin r × Fin k) (j : Crowd r N e) (c : Pool r k f) :
    0 ≤ cast P z s θ j c := by
  rcases j with ⟨c0,v⟩ | j <;> rcases c with ⟨c',b⟩ | g <;> simp only [cast]
  · have h1 := h.part_low θ.1 θ.2 c0 v
    have h2 := sub_nonneg.mpr (h.part_high θ.1 θ.2 c0 v)
    split
    · refine add_nonneg ?_ (by positivity)
      split
      · positivity
      · exact le_rfl
    · exact le_rfl
  · have h2 := sub_nonneg.mpr (h.part_high θ.1 θ.2 c0 v)
    positivity
  · exact le_rfl
  · have := h.cost θ.2; positivity

theorem prefix_sum (B : Ballot k) (i : Fin k) (t : ℝ) :
    ∑ b, (if B.symm b ≤ i then t/((i.val:ℝ)+1) else 0) = t := by
  rw [← Equiv.sum_comp B]
  simp only [Equiv.symm_apply_apply]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have : (univ.filter fun j : Fin k => j ≤ i) = Iic i := by ext j; simp
  rw [this,Fin.card_Iic]
  push_cast
  field_simp

theorem cast_sum (P : Fin N → Ballot k) (z : Fin k → ℝ) (s : Fin N → Fin k → ℝ) (hf : 0 < f)
    (θ : Fin r × Fin k) (j : Crowd r N e) : ∑ c : Pool r k f, cast P z s θ j c = z θ.2 := by
  have hf' : (0:ℝ) < f := Nat.cast_pos.mpr hf
  rw [Fintype.sum_sum_type]
  rcases j with ⟨c0,v⟩ | j <;> simp only [cast]
  · rw [Fintype.sum_prod_type]
    simp only
    rw [sum_eq_single c0 (fun c _ hc => sum_eq_zero fun b _ => if_neg hc) (by simp)]
    simp only [if_true]
    rw [sum_add_distrib,prefix_sum]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  · simp only [sum_const_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring

theorem Fits.cast_anti (h : Fits μ P z s) (θ : Fin r × Fin k) (j : Crowd r N e) (c c' : Pool r k f)
    (hc : order P j c ≤ order P j c') : cast P z s θ j c' ≤ cast P z s θ j c := by
  rcases j with ⟨c0,v⟩ | j
  · have h1 := h.part_low θ.1 θ.2 c0 v
    have h2 := sub_nonneg.mpr (h.part_high θ.1 θ.2 c0 v)
    have h3 : 0 ≤ (z θ.2-part P s θ.1 θ.2 c0 v)/((k:ℝ)+f) := by positivity
    have h4 : 0 ≤ part P s θ.1 θ.2 c0 v/((((P v).symm θ.2).val:ℝ)+1) := by positivity
    rcases c with ⟨c1,b⟩ | g <;> rcases c' with ⟨c2,b'⟩ | g' <;> simp only [cast,order] at hc ⊢
    · by_cases e1 : c1 = c0
      · by_cases e2 : c2 = c0
        · rw [if_pos e1,if_pos e2] at hc ⊢
          refine add_le_add ?_ le_rfl
          by_cases e3 : (P v).symm b' ≤ (P v).symm θ.2
          · rw [if_pos e3,if_pos ((Fin.le_def.mpr hc).trans e3)]
          · rw [if_neg e3]; split
            · exact h4
            · exact le_rfl
        · rw [if_neg e2,if_pos e1]
          refine add_nonneg ?_ h3
          split
          · exact h4
          · exact le_rfl
      · by_cases e2 : c2 = c0
        · rw [if_neg e1,if_pos e2] at hc
          have := ((P v).symm b').isLt
          omega
        · rw [if_neg e1,if_neg e2]
    · by_cases e1 : c1 = c0
      · rw [if_pos e1]
        refine le_add_of_nonneg_left ?_
        split
        · exact h4
        · exact le_rfl
      · rw [if_neg e1] at hc; omega
    · by_cases e2 : c2 = c0
      · rw [if_pos e2] at hc
        have := ((P v).symm b').isLt
        omega
      · rw [if_neg e2]; exact h3
    · exact le_rfl
  · have h1 := h.cost θ.2
    rcases c with ⟨c1,b⟩ | g <;> rcases c' with ⟨c2,b'⟩ | g' <;> simp only [cast,order] at hc ⊢
    · exact le_rfl
    · omega
    · positivity
    · exact le_rfl

theorem Fits.cast_own (h : Fits μ P z s) : (r:ℝ)*∑ v, Rankings.gain (s v) ≤
    ∑ θ : Fin r × Fin k, ∑ j : Crowd r N e, cast P z s θ j (.inl θ : Pool r k f) := by
  have h1 : (r:ℝ)*∑ v, Rankings.gain (s v) = ∑ c : Fin r, ∑ b, ∑ v, s v ((P v).symm b)/
      ((((P v).symm b).val:ℝ)+1) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    unfold Rankings.gain
    exact (Equiv.sum_comp (P v).symm fun i => s v i/((i.val:ℝ)+1)).symm
  rw [h1,Fintype.sum_prod_type]
  refine sum_le_sum fun c _ => sum_le_sum fun b _ => ?_
  rw [Fintype.sum_sum_type]
  refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun j _ => h.cast_low _ _ _)
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f:=fun c' => ∑ v, cast P z s (c,b) (.inl (c',v) : Crowd r N e)
    (.inl (c,b) : Pool r k f)) (fun c' _ => sum_nonneg fun v _ => h.cast_low _ _ _) (mem_univ c))
  refine sum_le_sum fun v _ => ?_
  have h2 := sub_nonneg.mpr (h.part_high c b c v)
  simp only [cast,if_true,le_refl]
  have h3 : part P s c b c v = s v ((P v).symm b) := by simp [part]
  rw [h3] at h2 ⊢
  exact le_add_of_nonneg_right (by positivity)

theorem Fits.cast_filler (h : Fits μ P z s) (hf : 0 < f) (g : Fin f) :
    ∑ θ : Fin r × Fin k, ∑ j : Crowd r N e, cast P z s θ j (.inr g : Pool r k f) ≤
      ((r*N+e:ℕ):ℝ)*(r*(μ*N))/f := by
  have hf' : (0:ℝ) < f := Nat.cast_pos.mpr hf
  have h1 (θ : Fin r × Fin k) (j : Crowd r N e) :
      cast P z s θ j (.inr g : Pool r k f) ≤ z θ.2/f := by
    rcases j with ⟨c0,v⟩ | j <;> simp only [cast]
    · have h2 := h.part_low θ.1 θ.2 c0 v
      have h3 := h.cost θ.2
      exact div_le_div₀ h3 (by linarith) hf' (by linarith [Nat.cast_nonneg (α:=ℝ) k])
    · exact le_rfl
  calc _ ≤ ∑ θ : Fin r × Fin k, ∑ _j : Crowd r N e, z θ.2/f :=
        sum_le_sum fun θ _ => sum_le_sum fun j _ => h1 θ j
    _ = ((r*N+e:ℕ):ℝ)*(r*∑ b, z b)/f := by
        simp only [sum_const,card_univ,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
          nsmul_eq_mul]
        rw [Fintype.sum_prod_type]
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [← mul_sum,← sum_div]
        ring
    _ ≤ _ := by have := h.budget; gcongr

theorem Fits.cast_active (h : Fits μ P z s) (hf : 0 < f) (c : Fin r) (b : Fin k) :
    ∑ θ : Fin r × Fin k, ∑ j : Crowd r N e, cast P z s θ j (.inl (c,b) : Pool r k f) ≤
      1+(N:ℝ)*(r*(μ*N))/f := by
  have hf' : (0:ℝ) < f := Nat.cast_pos.mpr hf
  have h1 (θ : Fin r × Fin k) : ∑ j : Crowd r N e, cast P z s θ j (.inl (c,b) : Pool r k f) ≤
      ∑ v, ((if (P v).symm b ≤ (P v).symm θ.2 then
        part P s θ.1 θ.2 c v/((((P v).symm θ.2).val:ℝ)+1) else 0)+z θ.2/f) := by
    rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [cast,sum_const_zero,add_zero]
    rw [sum_eq_single c (fun c' _ hc => sum_eq_zero fun v _ => if_neg (Ne.symm hc)) (by simp)]
    refine sum_le_sum fun v _ => ?_
    rw [if_pos rfl]
    have h2 := h.part_low θ.1 θ.2 c v
    have h3 := h.cost θ.2
    exact add_le_add le_rfl
      (div_le_div₀ h3 (by linarith) hf' (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
  refine (sum_le_sum fun θ _ => h1 θ).trans ?_
  simp only [sum_add_distrib]
  refine add_le_add ?_ ?_
  · refine le_trans (le_of_eq ?_) (h.load b)
    rw [Fintype.sum_prod_type]
    simp only [part]
    rw [sum_eq_single c (fun c' _ hc => sum_eq_zero fun b' _ => sum_eq_zero fun v _ => by
      rw [if_neg hc]; simp) (by simp)]
    simp only [if_true]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    unfold Rankings.later
    exact Equiv.sum_comp (P v).symm fun i => if (P v).symm b ≤ i then s v i/((i.val:ℝ)+1) else 0
  · simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← mul_sum,← sum_div]
    have := h.budget
    calc _ = (N:ℝ)*(r*∑ b, z b)/f := by ring
      _ ≤ _ := by gcongr

end

/-- The bound from r copies of the lists, for any data. -/
theorem Fits.replicate (h : Fits μ P z s) {r f : ℕ} (hμ : 0 ≤ μ) (hk : 0 < k) (hr : 0 < r)
    (hf : 0 < f) (hm : m = r*k+f) (hn : r*N ≤ n) {F : ℝ} (hF : F ∈ sizedFactors K n) :
    (r:ℝ)*∑ v, Rankings.gain (s v) ≤ F*(max 1 (μ*(n:ℝ)^2/f)+μ*N*n/f) := by
  have hf' : (0:ℝ) < f := Nat.cast_pos.mpr hf
  have : Nonempty (Fin r × Fin k) := ⟨(⟨0,hr⟩,⟨0,hk⟩)⟩
  have hrn : (r:ℝ)*N ≤ n := by exact_mod_cast hn
  have hcast : ((r*N+(n-r*N):ℕ):ℝ) = n := by rw [Nat.add_sub_cancel' hn]
  refine (h.cast_own (e:=n-r*N) (f:=f)).trans (sized_keys (K:=K)
    (by simp [Nat.add_sub_cancel' hn]) (by simp [hm]) (order P) (z:=fun θ => z θ.2)
    (fun θ => h.cost _) h.cast_low (cast_sum P z s hf) h.cast_anti Sum.inl ?_ hF)
  rintro (⟨c,b⟩ | g)
  · refine (h.cast_active hf c b).trans (add_le_add (le_max_left _ _) ?_)
    rw [div_le_div_iff_of_pos_right hf']
    calc (N:ℝ)*(r*(μ*N)) = μ*N*(r*N) := by ring
      _ ≤ _ := by gcongr
  · refine (h.cast_filler hf g).trans (le_add_of_le_of_nonneg (le_max_of_le_right ?_) (by positivity))
    rw [div_le_div_iff_of_pos_right hf',hcast]
    calc (n:ℝ)*(r*(μ*N)) = μ*n*(r*N) := by ring
      _ ≤ μ*n*n := by gcongr
      _ = _ := by ring

#print axioms JointRanks.Templates.Fits.replicate
end JointRanks.Templates
