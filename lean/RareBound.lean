import RareCases
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The lower bound with an explicit marking probability, and its leading term. -/
noncomputable section
namespace JointRanks.Rare
open Finset Filter Topology Real JointRanks.Reading
variable {L K h o T : ℕ}

theorem H_nonneg (h : ℕ) : 0 ≤ H h := sum_nonneg fun i _ => by positivity

theorem H_pos {h : ℕ} (hh : 0 < h) : 0 < H h :=
  sum_pos (fun i _ => by positivity) ⟨0,mem_range.mpr hh⟩

/-- Chance that a draw has the distinguished name among its first h names. -/
def marking (θ : ℝ) (h K : ℕ) : ℝ := h*(1-θ)/((K:ℝ)+h)

theorem marking_sizes (hh : 0 < h) (hhK : h < K) (hL : h+K ≤ L) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Sizes L K h (marking θ h K) := by
  have e1 : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have e2 : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have e3 : 0 < 1-θ := by linarith
  refine ⟨hh,hhK,hL,by unfold marking; positivity,?_⟩
  unfold marking
  rw [div_le_one (by positivity)]
  nlinarith

theorem marking_balance (hh : 0 < h) (hhK : h < K) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    marking θ h K * K ≤ h*(1-marking θ h K)*(1-θ) := by
  have e1 : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have e2 : (0:ℝ) < K := Nat.cast_pos.mpr (by omega)
  have e3 : 0 < 1-θ := by linarith
  have e : 1 - marking θ h K = (K+h*θ)/((K:ℝ)+h) := by unfold marking; field_simp; ring
  rw [e]
  unfold marking
  rw [div_mul_eq_mul_div,mul_div_assoc',div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have : 0 ≤ h*(1-θ)*(h*θ) := by positivity
  nlinarith

theorem marking_rational {θ : ℝ} (hθ : ∃ q : ℚ, (q:ℝ) = θ) : ∃ q : ℚ, (q:ℝ) = marking θ h K := by
  obtain ⟨q,rfl⟩ := hθ
  exact ⟨h*(1-q)/((K:ℚ)+h),by unfold marking; push_cast; rfl⟩

/-- The averaged bounds that a comparison of the two experiments must supply. -/
def Averaged (L K h T : ℕ) (p κ ε : ℝ) {o : ℕ} (limit : Asked T (L+o) → Prop) (hh : h ≤ L) : Prop :=
  ∀ r : Rule T (L+o) limit, ∃ X : ℝ, 0 ≤ X ∧ X ≤ 1 ∧
    ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, selects p hh r A a ≤
      ((powersetCard K (univ : Finset (Fin L))).card : ℝ) * (κ*X+ε) ∧
    ∑ a, ∑ A ∈ powersetCard K univ with a ∈ A, leaves p hh r A a ≤
      ((powersetCard K (univ : Finset (Fin L))).card : ℝ) * K * (κ*(1-X)+ε)

/-- The remainder in the denominator. It tends to one. -/
def excess (m L K h : ℕ) (κ ε : ℝ) : ℝ :=
  κ + 2*ε + h/((K:ℝ)-1) + H h*h*m/(K*((L:ℝ)-K))

theorem rare_bound {limit : Asked T (L+o) → Prop} (hl : limit fun _ => ∅) (hh : 0 < h)
    (hhK : h < K) (hL : h+K ≤ L) (hK : ((L+o:ℕ):ℝ)*H h ≤ (K:ℝ)^2) {θ : ℝ}
    (hr : ∃ q : ℚ, (q:ℝ) = θ) (h0 : 0 ≤ θ) (h1 : θ < 1) {κ ε : ℝ} (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (hyp : Averaged L K h T (marking θ h K) κ ε limit (by omega)) :
    (1-θ)*H h*(((L+o:ℕ):ℝ)-L) ≤
      distortion T (L+o) limit * (((K:ℝ)+h)*excess (L+o) L K h κ ε) := by
  have hs := marking_sizes hh hhK hL h0 h1
  have key := rare_lower hs (marking_rational hr) hκ hε hl hyp
  set p := marking θ h K
  set D := distortion T (L+o) limit
  have hD : 0 ≤ D := Real.sInf_nonneg fun F hF => hF.1
  have e1 : (0:ℝ) < h := Nat.cast_pos.mpr hh
  have e2 : (1:ℝ) < K := by exact_mod_cast (by omega : 1 < K)
  have e3 : 0 < 1-θ := by linarith
  have eL : (0:ℝ) < (L:ℝ)-K := by
    have : (K:ℝ)+1 ≤ L := by exact_mod_cast (by omega : K+1 ≤ L)
    linarith
  have hH := H_pos hh
  have ev : (0:ℝ) < ((h+o:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have em : ((h+o:ℕ):ℝ) ≤ ((L+o:ℕ):ℝ) := by exact_mod_cast (by omega : h+o ≤ L+o)
  have eg : p/h*H h = (1-θ)*H h/((K:ℝ)+h) := by unfold p marking; field_simp
  have epK : p ≤ h/K := by
    unfold p marking
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ h*(h:ℝ) + h*θ*K := by positivity
    nlinarith
  have hmax : max (p/h*H h/K) (1/((h+o:ℕ):ℝ)) = 1/((h+o:ℕ):ℝ) := by
    refine max_eq_right ?_
    calc p/h*H h/K ≤ (h/K)/h*H h/K := by gcongr
      _ = H h/(K:ℝ)^2 := by field_simp
      _ ≤ 1/((L+o:ℕ):ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (ev.trans_le em)]; linarith
      _ ≤ _ := one_div_le_one_div_of_le ev em
  rw [hmax,eg] at key
  have h2 : ((κ+2*ε)*(1/((h+o:ℕ):ℝ)) + crumb L K h o p)*((h+o:ℕ):ℝ) ≤ excess (L+o) L K h κ ε := by
    unfold crumb excess
    have t1 : (κ+2*ε)*(1/((h+o:ℕ):ℝ))*((h+o:ℕ):ℝ) = κ+2*ε := by field_simp
    have t2 : h/(((K:ℝ)-1)*((h+o:ℕ):ℝ))*((h+o:ℕ):ℝ) = h/((K:ℝ)-1) := by
      have : (K:ℝ)-1 ≠ 0 := by linarith
      field_simp
    have t3 : H h*p/((L:ℝ)-K)*((h+o:ℕ):ℝ) ≤ H h*h*((L+o:ℕ):ℝ)/(K*((L:ℝ)-K)) := by
      calc _ ≤ H h*(h/K)/((L:ℝ)-K)*((L+o:ℕ):ℝ) := by gcongr
        _ = _ := by field_simp
    have t4 : ((κ+2*ε)*(1/((h+o:ℕ):ℝ)) + (h/(((K:ℝ)-1)*((h+o:ℕ):ℝ)) + H h*p/((L:ℝ)-K)))*
        ((h+o:ℕ):ℝ) = (κ+2*ε)*(1/((h+o:ℕ):ℝ))*((h+o:ℕ):ℝ) +
          (h/(((K:ℝ)-1)*((h+o:ℕ):ℝ))*((h+o:ℕ):ℝ) + H h*p/((L:ℝ)-K)*((h+o:ℕ):ℝ)) := by ring
    rw [t4,t1,t2]
    linarith
  have h3 : (1-θ)*H h*((h+o:ℕ):ℝ) ≤ D*(((K:ℝ)+h)*excess (L+o) L K h κ ε) := by
    have := mul_le_mul_of_nonneg_right key ev.le
    rw [mul_assoc D] at this
    have h4 := this.trans (mul_le_mul_of_nonneg_left h2 hD)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h4
    calc _ ≤ _ := h4
      _ = _ := by ring
  refine le_trans ?_ h3
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  push_cast
  linarith

/-- Leading term of the finite bound along any filter. -/
theorem ratio_lower {ι : Type} {l : Filter ι} {m H' K' h' L' θ E D : ι → ℝ}
    (hm : ∀ᶠ i in l, 0 < m i) (hH : ∀ᶠ i in l, 0 < H' i) (hK : ∀ᶠ i in l, 0 < K' i)
    (h1 : Tendsto (fun i => K' i/√(m i*H' i)) l (𝓝 1))
    (h2 : Tendsto (fun i => h' i/K' i) l (𝓝 0)) (h3 : Tendsto (fun i => L' i/m i) l (𝓝 0))
    (h4 : Tendsto θ l (𝓝 0)) (h5 : Tendsto E l (𝓝 1))
    (key : ∀ᶠ i in l, (1-θ i)*H' i*(m i-L' i) ≤ D i*((K' i+h' i)*E i)) {c : ℝ} (hc : c < 1) :
    ∀ᶠ i in l, c*√(m i*H' i) ≤ D i := by
  have hd : Tendsto (fun i => K' i/√(m i*H' i)*(1+h' i/K' i)*E i) l (𝓝 1) := by
    simpa using (h1.mul (h2.const_add 1)).mul h5
  have hf : Tendsto (fun i => (1-θ i)*(1-L' i/m i)/(K' i/√(m i*H' i)*(1+h' i/K' i)*E i)) l (𝓝 1) := by
    have h := ((h4.const_sub 1).mul (h3.const_sub 1)).div hd one_ne_zero
    rw [sub_zero,mul_one,div_one] at h
    exact h
  filter_upwards [hm,hH,hK,key,hf.eventually (lt_mem_nhds hc),
    hd.eventually (lt_mem_nhds zero_lt_one)] with i hm hH hK key hf hd
  have hs : 0 < √(m i*H' i) := sqrt_pos.mpr (mul_pos hm hH)
  have hss : √(m i*H' i)*√(m i*H' i) = m i*H' i := mul_self_sqrt (mul_pos hm hH).le
  rw [lt_div_iff₀ hd] at hf
  set s := √(m i*H' i)
  have e1 : (K' i+h' i)*E i = s*(K' i/s*(1+h' i/K' i)*E i) := by field_simp
  have e2 : (1-θ i)*H' i*(m i-L' i) = s*s*((1-θ i)*(1-L' i/m i)) := by rw [hss]; field_simp
  rw [e1,e2] at key
  have h6 : s*s*(c*(K' i/s*(1+h' i/K' i)*E i)) ≤ D i*(s*(K' i/s*(1+h' i/K' i)*E i)) :=
    (mul_le_mul_of_nonneg_left hf.le (by positivity)).trans key
  have h7 : c*s*(s*(K' i/s*(1+h' i/K' i)*E i)) ≤ D i*(s*(K' i/s*(1+h' i/K' i)*E i)) := by linarith
  exact le_of_mul_le_mul_right h7 (mul_pos hs hd)

#print axioms JointRanks.Rare.rare_bound
#print axioms JointRanks.Rare.ratio_lower
end JointRanks.Rare
