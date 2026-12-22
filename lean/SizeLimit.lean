import SizeBound
import TableLimit
import Mathlib.NumberTheory.Harmonic.Bounds

/-! The electorate-size theorem for tables of order one, and Theorem 1 when all head-to-head
totals are supplied. -/
noncomputable section
namespace JointRanks.Size
open Finset Equiv Filter Topology Real JointRanks.Reading JointRanks.Rare JointRanks.Degree

/-- Position counts and all head-to-head totals. -/
abbrev both (m : ℕ) : Set (Ballot m → ℤ) := tableStats m 1 ∪ pairStats m

/-- The unrestricted cost for d = 1. -/
def scale (m : ℕ) : ℝ := √((m:ℝ)*log m/2)

theorem harm_eq (b : ℕ) : harm b = (_root_.harmonic b:ℝ) := by
  unfold harm _root_.harmonic
  rw [Fin.sum_univ_eq_sum_range (fun j => 1/((j:ℝ)+1))]
  push_cast
  exact sum_congr rfl fun j _ => one_div _

theorem harm_log (b : ℕ) : log ((b:ℝ)+1) ≤ harm b := by
  rw [harm_eq]; exact_mod_cast log_add_one_le_harmonic b

theorem harm_one {b : ℕ} (hb : 0 < b) : 1 ≤ harm b := by
  have : NeZero b := ⟨hb.ne'⟩
  have h := single_le_sum (f:=fun j : Fin b => 1/((j.val:ℝ)+1)) (fun j _ => by positivity)
    (mem_univ (⟨0,hb⟩ : Fin b))
  simpa [harm] using h

/-- The lower bound with all choices left open. -/
theorem size_finite {m g b R q rest : ℕ} (hg : 0 < g) (hR : 0 < R) (hb : 0 < b) (hq : 0 < q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1/2) (hroom : (g*b+R*b+1:ℝ) ≤ η*m)
    (hrest : rest ≤ R*b*(2*(g+1))) (hY : ((g:ℝ)*b)^2 ≤ m*harm b) {F : ℝ}
    (hF : F ∈ sizedFactors (both m) (q*(R*b*(2*(g+1)))+rest)) :
    (g*b:ℝ) ≤ F*((1+1/g)/(1-η)+g/R+2/q) := by
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hR' : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have hm : (0:ℝ) < m := by
    by_contra h
    have : η*m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hη.le (not_lt.mp h)
    have : 0 < (g*b+R*b+1:ℝ) := by positivity
    linarith
  have hH := harm_one hb
  set H := harm b with hHd
  have hbR : (b:ℝ) ≤ R*b := le_mul_of_one_le_left hb'.le (Nat.one_le_cast.mpr hR)
  have hηm : η*m ≤ m/2 := by nlinarith
  obtain ⟨u,hu⟩ : ∃ u, m = u+g*b := by
    refine ⟨m-g*b,(Nat.sub_add_cancel ?_).symm⟩
    have : (g*b:ℝ) ≤ m := by nlinarith [mul_pos hR' hb']
    exact_mod_cast this
  have huR : (m:ℝ) = u+g*b := by rw [hu]; push_cast; ring
  have hum : (1-η)*m+R*b+1 ≤ u := by linarith
  have h1η : 0 < 1-η := by linarith
  have hw : 0 < R*b := Nat.mul_pos hR hb
  have hu1 : 1 ≤ u := by
    have : (1:ℝ) ≤ u := by nlinarith [mul_pos hR' hb',mul_pos h1η hm]
    exact_mod_cast this
  let P := R*b*((u-1)/(R*b))+1
  have hPu : P ≤ u := by have := Nat.mul_div_le (u-1) (R*b); omega
  have hPl : (1-η)*m ≤ P := by
    have h1 := Nat.lt_mul_div_succ (u-1) hw
    have h2 : u < P+R*b := by
      have : R*b*((u-1)/(R*b)+1) = R*b*((u-1)/(R*b))+R*b := by ring
      omega
    have h3 : (u:ℝ) < P+R*b := by exact_mod_cast h2
    linarith
  have hc : P.Coprime (R*b) := by
    change (R*b*((u-1)/(R*b))+1).Coprime (R*b)
    rw [Nat.coprime_mul_left_add_left]
    exact Nat.coprime_one_left _
  have hbm : (b:ℝ) ≤ m/2 := by nlinarith [mul_pos hg' hb']
  have hbP : b ≤ P := by
    have : (b:ℝ) ≤ P := by nlinarith
    exact_mod_cast this
  have hD : 0 < (1-η)*m := mul_pos h1η hm
  have hP0 : (0:ℝ) < P := hD.trans_le hPl
  have hu0 : (0:ℝ) < u := by linarith [mul_pos hR' hb']
  have e1 : ((g:ℝ)*b)^2/u ≤ H/(1-η) := by
    calc _ ≤ m*H/((1-η)*m) := div_le_div₀ (by positivity) hY hD (by linarith [mul_pos hR' hb'])
      _ = _ := by field_simp
  have e2 : ((g:ℝ)*b)^2/P ≤ H/(1-η) := by
    calc _ ≤ m*H/((1-η)*m) := div_le_div₀ (by positivity) hY hD hPl
      _ = _ := by field_simp
  set c := (1+1/(g:ℝ))/(1-η)+g/R with hcd
  have hc0 : 0 < c := by positivity
  have h1 : 2*R*harm b+(g*b)*(2*(R*b)/u) ≤ 2*R*H*c := by
    have : (g*b:ℝ)*(2*(R*b)/u) = 2*R*(((g:ℝ)*b)^2/u/g) := by field_simp
    rw [this]
    have h2 : ((g:ℝ)*b)^2/u/g ≤ H/(1-η)/g := by gcongr
    have h3 : H ≤ H/(1-η) := by rw [le_div_iff₀ h1η]; nlinarith
    calc _ ≤ 2*R*(H/(1-η)+H/(1-η)/g) := by
          have := mul_le_mul_of_nonneg_left (add_le_add h3 h2) (show 0 ≤ 2*(R:ℝ) by positivity)
          rw [← hHd]; linarith
      _ ≤ 2*R*(H/(1-η)+H/(1-η)/g+H*(g/R)) := by
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ = _ := by rw [hcd]; field_simp
  have h2 : 2*g*∑ j : Fin b, ((j.val*(R*b):ℝ)/P+1)/((j.val:ℝ)+1)+(g*b)*(2*(R*b)*g/u) ≤ 2*R*H*c := by
    have h3 : ∑ j : Fin b, ((j.val*(R*b):ℝ)/P+1)/((j.val:ℝ)+1) ≤ b*((R*b)/P)+H := by
      have h4 (j : Fin b) : ((j.val*(R*b):ℝ)/P+1)/((j.val:ℝ)+1) ≤ (R*b)/P+1/((j.val:ℝ)+1) := by
        have h5 : (0:ℝ) < (j.val:ℝ)+1 := by positivity
        rw [add_div]
        refine add_le_add ?_ le_rfl
        rw [div_le_iff₀ h5,mul_div_assoc]
        have : (0:ℝ) ≤ R*b/P := by positivity
        linarith
      refine (sum_le_sum fun j _ => h4 j).trans (le_of_eq ?_)
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; rfl
    have h5 : 2*g*(b*((R*b)/P)+H) = 2*R*(((g:ℝ)*b)^2/P/g+H*(g/R)) := by field_simp
    have h6 : (g*b:ℝ)*(2*(R*b)*g/u) = 2*R*(((g:ℝ)*b)^2/u) := by field_simp
    calc _ ≤ 2*g*(b*((R*b)/P)+H)+(g*b)*(2*(R*b)*g/u) := by gcongr
      _ = 2*R*(((g:ℝ)*b)^2/P/g+H*(g/R)+((g:ℝ)*b)^2/u) := by rw [h5,h6]; ring
      _ ≤ 2*R*(H/(1-η)/g+H*(g/R)+H/(1-η)) := by gcongr
      _ = _ := by rw [hcd]; field_simp; ring
  rw [hu] at hF
  have key := size_bound hg hb (by omega) hPu hbP hc h1 h2 hF
  have hF0 := hF.1
  have h7 : (g*b:ℝ)*(rest/(u+g*b:ℕ)) ≤ q*(2*R*H*(2/q)) := by
    have h8 : (rest:ℝ) ≤ R*b*(4*g) := by
      have h9 : (rest:ℝ) ≤ R*b*(2*(g+1)) := by exact_mod_cast hrest
      refine h9.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have : (1:ℝ) ≤ g := Nat.one_le_cast.mpr hg
      linarith
    rw [← hu]
    calc _ ≤ (g*b:ℝ)*(R*b*(4*g)/m) := by gcongr
      _ = 4*R*(((g:ℝ)*b)^2/m) := by field_simp
      _ ≤ 4*R*H := by gcongr; rw [div_le_iff₀ hm]; linarith
      _ = _ := by field_simp; ring
  have h8 : (g*b:ℝ)*(q*(2*R*H)) ≤ F*(c+2/q)*(q*(2*R*H)) := by
    refine key.trans ?_
    calc _ ≤ F*(q*(2*R*H*c)+q*(2*R*H*(2/q))) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right h8 (by positivity)

theorem scale_sq (m : ℕ) : scale m^2 = m*log m/2 :=
  sq_sqrt (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg m)) two_pos.le)

theorem scale_nonneg (m : ℕ) : 0 ≤ scale m := sqrt_nonneg _

/-- The square condition when b+1 is at least √m. -/
theorem square_room {m g b : ℕ} (hm : 0 < m) (h1 : (g*b:ℝ) ≤ scale m) (h2 : √(m:ℝ) ≤ b+1) :
    ((g:ℝ)*b)^2 ≤ m*harm b := by
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h3 : log m/2 ≤ harm b := by
    refine le_trans ?_ (harm_log b)
    rw [← log_sqrt hm'.le]
    exact log_le_log (sqrt_pos.mpr hm') h2
  calc _ ≤ scale m^2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = m*(log m/2) := by rw [scale_sq]; ring
    _ ≤ _ := by gcongr

theorem scale_small (c : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ m : ℕ in atTop, c*scale m+1 ≤ η*m := by
  have h1 : Tendsto (fun m : ℕ => log (m:ℝ)/m) atTop (𝓝 0) := by
    have := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    exact this
  set c' := |c|+1 with hc
  have hc0 : 0 < c' := by positivity
  filter_upwards [h1.eventually_lt_const (show 0 < (η/(2*c'))^2 by positivity),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/η),eventually_gt_atTop 0] with m h2 h3 h4
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr h4
  have h5 : scale m ≤ η/(2*c')*m := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [scale_sq]
    rw [div_lt_iff₀ hm] at h2
    have h6 := mul_le_mul_of_nonneg_left h2.le hm.le
    have h7 := mul_nonneg hm.le (log_natCast_nonneg m)
    nlinarith
  have h6 : c*scale m ≤ c'*scale m :=
    mul_le_mul_of_nonneg_right (by have := le_abs_self c; linarith) (scale_nonneg m)
  have h7 : c'*scale m ≤ η/2*m := by
    calc _ ≤ c'*(η/(2*c')*m) := by gcongr
      _ = _ := by field_simp
  have h8 : 1 ≤ η/2*m := by rw [div_le_iff₀ hη] at h3; linarith
  linarith

theorem scale_top : Tendsto scale atTop atTop := by
  have h1 : Tendsto (fun m : ℕ => (m:ℝ)*log m/2) atTop atTop := by
    refine Tendsto.atTop_div_const two_pos ?_
    exact tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_sqrt_atTop.comp h1

/-- The sharp lower bound for n voters when n is a large multiple of the unrestricted cost. -/
theorem size_sharp {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∃ C : ℝ, ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
    C*scale m ≤ n → (1-ε)*scale m ≤ sizedCost (both m) n := by
  set δ := ε/6 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨g,hg⟩ := exists_nat_gt (1/δ)
  have hg0 : (0:ℝ) < g := (by positivity : (0:ℝ) < 1/δ).trans hg
  have hgp : 0 < g := Nat.cast_pos.mp hg0
  have hgδ : 1/(g:ℝ) ≤ δ := by rw [div_le_iff₀ hg0]; rw [div_lt_iff₀ hδ0] at hg; linarith
  refine ⟨4*(g^2:ℕ)*(g+1),?_⟩
  have hL : ∀ᶠ m : ℕ in atTop, (8*(g:ℝ)^2) ≤ log m :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [scale_small (1+g^2) hδ0,scale_top.eventually_ge_atTop (g/δ),
    scale_top.eventually_ge_atTop (2*g),hL,eventually_gt_atTop 0] with m h1 h2 h3 h4 hm n hn
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  set b := ⌊scale m/g⌋₊ with hb
  have hsg : 0 ≤ scale m/g := div_nonneg (scale_nonneg m) hg0.le
  have hb1 : (b:ℝ) ≤ scale m/g := Nat.floor_le hsg
  have hb2 : scale m/g < b+1 := Nat.lt_floor_add_one _
  have hb0 : 0 < b := Nat.floor_pos.mpr (by rw [le_div_iff₀ hg0]; linarith)
  have hgb : (g*b:ℝ) ≤ scale m := by rw [le_div_iff₀ hg0] at hb1; linarith
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr hb0
  have hR : 0 < g^2 := pow_pos hgp 2
  set n₀ := g^2*b*(2*(g+1)) with hn₀
  have hn0 : 0 < n₀ := Nat.mul_pos (Nat.mul_pos hR hb0) (by omega)
  have hn1 : (n₀:ℝ) ≤ 4*(g^2:ℕ)*scale m := by
    rw [hn₀]; push_cast
    have : (1:ℝ) ≤ g := Nat.one_le_cast.mpr hgp
    calc _ ≤ (g:ℝ)^2*b*(4*g) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4*(g:ℝ)^2*(g*b) := by ring
      _ ≤ _ := by gcongr
  have hq : g+1 ≤ n/n₀ := by
    rw [Nat.le_div_iff_mul_le hn0]
    have : (((g+1)*n₀:ℕ):ℝ) ≤ n := by
      push_cast
      refine le_trans ?_ hn
      calc _ ≤ ((g:ℝ)+1)*(4*(g^2:ℕ)*scale m) := by gcongr
        _ = _ := by ring
    exact_mod_cast this
  have hn : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    rw [this,Nat.zero_div] at hq; omega
  refine le_csInf ⟨_,sized_nonempty hm hn _⟩ fun F hF => ?_
  rw [show n = n/n₀*n₀+n%n₀ from (Nat.div_add_mod' n n₀).symm] at hF
  have h5 : √(m:ℝ) ≤ b+1 := by
    refine le_trans ?_ hb2.le
    rw [le_div_iff₀ hg0]
    unfold scale
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow,sq_sqrt hm'.le]
    nlinarith
  have key := size_finite hgp hR hb0 (show 0 < n/n₀ by omega) hδ0 (by linarith)
    (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hb1 hg0.le,
          mul_le_mul_of_nonneg_left (show (b:ℝ) ≤ scale m from hb1.trans
            (div_le_self (scale_nonneg m) (Nat.one_le_cast.mpr hgp))) (sq_nonneg (g:ℝ))])
    (Nat.mod_lt _ hn0).le (square_room hm hgb h5) hF
  have hF0 := hF.1
  have h6 : (1+1/(g:ℝ))/(1-δ)+g/(g^2:ℕ)+2/(n/n₀:ℕ) ≤ (1+δ)/(1-δ)+3*δ := by
    have a1 : (g:ℝ)/(g^2:ℕ) ≤ δ := by
      refine le_trans (le_of_eq ?_) hgδ
      push_cast; field_simp
    have a2 : (2:ℝ)/(n/n₀:ℕ) ≤ 2*δ := by
      have : (g:ℝ) ≤ (n/n₀:ℕ) := by exact_mod_cast (Nat.le_succ g).trans hq
      calc _ ≤ 2/(g:ℝ) := by gcongr
        _ = 2*(1/g) := by ring
        _ ≤ _ := by gcongr
    have a3 : (1+1/(g:ℝ))/(1-δ) ≤ (1+δ)/(1-δ) := by
      refine div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h7 : (1-δ)*scale m ≤ g*b := by
    have h8 : scale m < g*b+g := by rw [div_lt_iff₀ hg0] at hb2; linarith
    have h9 : (g:ℝ) ≤ δ*scale m := by rw [div_le_iff₀ hδ0] at h2; linarith
    linarith
  have h1δ : 0 < 1-δ := by linarith
  have h8 : (1-δ)*scale m ≤ F*((1+δ)/(1-δ)+3*δ) := h7.trans (key.trans (by gcongr))
  have h9 : (1-δ)^2*scale m ≤ F*(1+4*δ) := by
    have e1 : ((1+δ)/(1-δ)+3*δ)*(1-δ) ≤ 1+4*δ := by
      rw [add_mul,div_mul_cancel₀ _ h1δ.ne']; nlinarith
    calc _ = ((1-δ)*scale m)*(1-δ) := by ring
      _ ≤ F*((1+δ)/(1-δ)+3*δ)*(1-δ) := by gcongr
      _ = F*(((1+δ)/(1-δ)+3*δ)*(1-δ)) := by ring
      _ ≤ _ := by gcongr
  have h10 : (1-ε)*(1+4*δ) ≤ (1-δ)^2 := by
    have : ε = 6*δ := by rw [hδ]; ring
    rw [this]; nlinarith
  have h11 := mul_le_mul_of_nonneg_right h10 (scale_nonneg m)
  have h12 : ((1-ε)*scale m)*(1+4*δ) ≤ F*(1+4*δ) := by linarith
  exact le_of_mul_le_mul_right h12 (by positivity)

#print axioms JointRanks.Size.size_finite
#print axioms JointRanks.Size.size_sharp
end JointRanks.Size
