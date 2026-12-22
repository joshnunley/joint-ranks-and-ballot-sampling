import DiluteScale

/-! The lower bound with a less frequent group. -/
noncomputable section
namespace JointRanks.Rare
open Finset Real JointRanks.Reading
variable {s ℓ β ρ : ℝ} {L K h N d T m : ℕ}

theorem exp_half (x : ℝ) (n : ℕ) (hx : x ≤ n) : (1/2:ℝ)^n ≤ exp (-(x/2)) := by
  have h1 : (1/2:ℝ) ≤ exp (-(1/2)) := by
    have := add_one_le_exp (-(1/2):ℝ); linarith
  calc (1/2:ℝ)^n ≤ exp (-(1/2))^n := pow_le_pow_left₀ (by norm_num) h1 n
    _ = exp (n*(-(1/2))) := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith)

theorem one_add_pow_exp {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : (1+a)^n ≤ exp (n*a) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp a]) n

namespace Sized
variable (z : Sized s ℓ β L K h N d ρ)
include z

/-- Many hidden names. -/
theorem hidden_small {x : ℕ} (hN : N = T*d) (hT : (T:ℝ) ≤ N) (hx : 4*(N*ρ)+2*ℓ ≤ x)
    (hm : exp ℓ = s^2) :
    K*((1/2)^(x+1) * (1+ρ)^(T*d) * (1+h*ρ/(8*K))^T) ≤ 1 := by
  have hr := z.r0
  have hK := z.Kpos
  have hh := z.hpos
  set p := (h:ℝ)*ρ/(8*K)
  have hp0 : 0 ≤ p := by positivity
  have h1 := exp_half (4*(N*ρ)+2*ℓ) (x+1) (by push_cast; linarith)
  have h2 := one_add_pow_exp hr.le (T*d)
  have h3 := one_add_pow_exp hp0 T
  have h4 : (T:ℝ)*p ≤ N*ρ := mul_le_mul hT (by linarith [z.p_le]) hp0 (Nat.cast_nonneg _)
  have h5 : (K:ℝ) ≤ s^2 := by
    have := z.Kl
    have h6 := z.small (n:=1) (by norm_num)
    have hs := z.s0
    rw [pow_one] at h6
    nlinarith
  rw [← hN] at h2
  calc _ ≤ K*(exp (-((4*(N*ρ)+2*ℓ)/2)) * exp (N*ρ) * exp (T*p)) := by rw [← hN]; gcongr
    _ ≤ K*(exp (-((4*(N*ρ)+2*ℓ)/2)) * exp (N*ρ) * exp (N*ρ)) := by gcongr
    _ = K*exp (-ℓ) := by rw [← exp_add,← exp_add]; congr 2; ring
    _ ≤ s^2*exp (-ℓ) := by gcongr
    _ = 1 := by rw [← hm,← exp_add,add_neg_cancel,exp_zero]

/-- Two companions that occur elsewhere. -/
theorem twice_small (hN : N = T*d) (hT : (T:ℝ) ≤ N) :
    ∃ w : ℝ, 1 ≤ w ∧ K*(T*(h*ρ/(8*K) * (1/w^2 *
      ((1+w*(T*d:ℕ)*(1/(((L-K:ℕ):ℝ)-d)))^d * (1+w*d*(1/(((L-K:ℕ):ℝ)-d)))^(T*d))))) ≤ 1 := by
  have hr := z.r0
  have hr1 := z.r16
  have hK := z.Kpos
  have hh := z.hpos
  have hs := z.s0
  have hl := z.lpos
  have hl1 := z.l0
  have hNp := z.Npos
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one z.d1)
  have hg := z.gap.1
  have hL := z.L1
  have hM : s^2/(4*ℓ) ≤ ((L-K:ℕ):ℝ)-d := by
    rw [z.sub]
    have : s^2/(4*ℓ) = s^2/(2*ℓ)/2 := by field_simp; ring
    linarith
  have hM0 : 0 < s^2/(4*ℓ) := by positivity
  set w := s^2/(4*ℓ)/(N*d)
  have hw0 : 0 < w := by positivity
  set lam := 1/(((L-K:ℕ):ℝ)-d)
  have hlam0 : 0 < lam := one_div_pos.mpr (hM0.trans_le hM)
  have hlam : lam ≤ 1/(s^2/(4*ℓ)) := one_div_le_one_div_of_le hM0 hM
  have hwl : w*(N*d)*lam ≤ 1 := by
    calc w*(N*d)*lam ≤ w*(N*d)*(1/(s^2/(4*ℓ))) := by gcongr
      _ = 1 := by unfold w; field_simp
  refine ⟨w,?_,?_⟩
  · rw [le_div_iff₀ (by positivity),one_mul]
    refine z.N2.trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc s*ℓ^2*(4*ℓ) = s*(4*ℓ^3) := by ring
      _ ≤ s*s := by
          refine mul_le_mul_of_nonneg_left ?_ hs.le
          have := z.small (n:=3) (by norm_num)
          have : 0 ≤ ℓ^3 := by positivity
          linarith
      _ = _ := (sq s).symm
  · rw [← hN]
    have h1 : (1+w*N*lam)^d ≤ exp 1 := (one_add_pow_exp (by positivity) d).trans (exp_le_exp.mpr
      (by calc (d:ℝ)*(w*N*lam) = w*(N*d)*lam := by ring
            _ ≤ 1 := hwl))
    have h2 : (1+w*d*lam)^N ≤ exp 1 := (one_add_pow_exp (by positivity) N).trans (exp_le_exp.mpr
      (by calc (N:ℝ)*(w*d*lam) = w*(N*d)*lam := by ring
            _ ≤ 1 := hwl))
    have h3 : exp 1 * exp 1 ≤ 16 := by
      have e1 := add_one_le_exp (-(1/2):ℝ)
      have e2 : exp (-(1/2):ℝ) * exp (1/2) = 1 := by rw [← exp_add]; norm_num
      have e3 := exp_pos (1/2)
      have e4 : exp (1/2) ≤ 2 := by nlinarith
      have e5 : exp 1 = exp (1/2) * exp (1/2) := by rw [← exp_add]; norm_num
      have e6 : exp 1 ≤ 4 := by rw [e5]; nlinarith
      have := exp_pos 1
      nlinarith
    have h4 : (T:ℝ)*h ≤ s^2/ℓ^7 := by
      calc (T:ℝ)*h ≤ (s*ℓ)*(s/ℓ^8) := mul_le_mul (hT.trans z.N1) z.h2 hh.le (by positivity)
        _ = _ := by field_simp
    have h5 : 1/w^2 ≤ 16*ℓ^6/s^2 := by
      have e1 : 1/w^2 = 16*ℓ^2*(N*d)^2/s^4 := by unfold w; field_simp; ring
      rw [e1]
      have e2 := pow_le_pow_left₀ (by positivity) z.N2 2
      calc _ ≤ 16*ℓ^2*(s*ℓ^2)^2/s^4 := by gcongr
        _ = _ := by field_simp
    calc _ ≤ K*(T*(h*ρ/(8*K) * (1/w^2 * (exp 1 * exp 1)))) := by gcongr
      _ = (T*h)*ρ/8*(1/w^2)*(exp 1*exp 1) := by field_simp
      _ ≤ (s^2/ℓ^7)*(1/16)/8*(16*ℓ^6/s^2)*16 := by gcongr
      _ = 2/ℓ := by field_simp; norm_num
      _ ≤ 1 := by rw [div_le_one hl]; linarith

theorem harmonic_size (hm : exp ℓ = s^2) : ℓ/4 ≤ H h ∧ H h ≤ ℓ := by
  have hh := z.hpos
  have hs := z.s0
  have hl := z.lpos
  have hl1 := z.l0
  have h5 : ℓ = 2*log s := by
    have h6 : log (exp ℓ) = log (s^2) := by rw [hm]
    rw [log_exp,log_pow] at h6
    exact_mod_cast h6
  constructor
  · refine le_trans ?_ (log_le_H h)
    have h1 : √s ≤ (h:ℝ)+1 := by
      have h2 : s/(ℓ^8*2) ≤ h := by
        have := z.h1
        rwa [mul_comm] at this
      refine le_trans ?_ (h2.trans (by linarith))
      rw [le_div_iff₀ (by positivity)]
      have h3 : ℓ^8*2 ≤ √s := by
        refine le_sqrt_of_sq_le ?_
        calc (ℓ^8*2)^2 = 4*ℓ^16 := by ring
          _ ≤ 1000*ℓ^16 := by gcongr; norm_num
          _ ≤ s := z.small (by norm_num)
      calc √s*(ℓ^8*2) ≤ √s*√s := mul_le_mul_of_nonneg_left h3 (sqrt_nonneg _)
        _ = s := mul_self_sqrt hs.le
    have h4 : log (√s) = ℓ/4 := by rw [log_sqrt hs.le]; linarith
    rw [← h4]
    exact log_le_log (sqrt_pos.mpr hs) h1
  · refine (H_le_log h).trans ?_
    have h1 : log h ≤ log s := log_le_log hh (by linarith [z.hsmall])
    linarith

/-- The factor lost in the comparison. -/
theorem factor {x : ℕ} (hN : N = T*d) (hx2 : (x:ℝ) ≤ 4*(N*ρ)+2*ℓ+1) {e : ℝ} (he0 : 0 ≤ e)
    (he : K*e ≤ 2) : ((T*d:ℕ):ℝ)*(h/((L:ℝ)-(T*d:ℕ))) ≤ 1/2 ∧
      (1-((T*d:ℕ):ℝ)*(h/((L:ℝ)-(T*d:ℕ))))⁻¹ * (2*(1-(x:ℝ)/K)⁻¹ + K*e) ≤ 12 := by
  have hK := z.Kpos
  have hh := z.hpos
  have hs := z.s0
  have hl := z.lpos
  have hl1 := z.l0
  have hr := z.r0
  have hLb := z.Lbig
  have hNl := z.N1
  have hsl : 0 < s*ℓ := by positivity
  have hbN : ((T*d:ℕ):ℝ)*(h/((L:ℝ)-(T*d:ℕ))) ≤ 1/2 := by
    rw [← hN,mul_div_assoc',div_le_div_iff₀ (by linarith) (by norm_num)]
    have h1 : (N:ℝ)*h ≤ s^2/ℓ^7 := by
      calc (N:ℝ)*h ≤ (s*ℓ)*(s/ℓ^8) := mul_le_mul z.N1 z.h2 hh.le (by positivity)
        _ = _ := by field_simp
    have h2 : s^2/ℓ^7 ≤ L/4 := by
      have h3 := z.L1
      have h4 : s^2/ℓ^7 ≤ s^2/(8*ℓ) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        calc 8*ℓ ≤ ℓ^6*ℓ := by
              gcongr
              exact (by linarith : (8:ℝ) ≤ ℓ).trans (le_self_pow₀ (by linarith) (by norm_num))
          _ = _ := by ring
      have h5 : s^2/(8*ℓ) = s^2/(2*ℓ)/4 := by field_simp; ring
      linarith
    linarith
  refine ⟨hbN,?_⟩
  have hxK : (x:ℝ)/K ≤ 1/2 := by
    have h1 := (z.count hx2 (y:=0) (by push_cast; positivity)).2
    rw [div_le_iff₀ hK]
    push_cast at h1
    linarith
  have h1 : (1-((T*d:ℕ):ℝ)*(h/((L:ℝ)-(T*d:ℕ))))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : (1-(x:ℝ)/K)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h4 : 0 ≤ (1-(x:ℝ)/K)⁻¹ := inv_nonneg.mpr (by linarith)
  have h6 : 2*(1-(x:ℝ)/K)⁻¹ + K*e ≤ 6 := by linarith
  calc _ ≤ (2:ℝ)*6 := mul_le_mul h1 h6 (by positivity) (by norm_num)
    _ = 12 := by norm_num

theorem mark_term (hH : H h ≤ ℓ) : H h*(h*ρ/(8*K)/((L:ℝ)-K)) ≤ 1/s^2 := by
  have hr := z.r0
  have hr1 := z.r16
  have hK := z.Kpos
  have hh := z.hpos
  have hs := z.s0
  have hl := z.lpos
  have hl1 := z.l0
  have hL1 := z.L1
  have hL0 : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hL1
  have hLK : (L:ℝ)/2 ≤ (L:ℝ)-K := by linarith [z.gap.1,Nat.cast_nonneg (α:=ℝ) d]
  have b1 : (h:ℝ)/K ≤ 1/ℓ^8 := by
    rw [div_le_div_iff₀ hK (by positivity)]
    have := z.h2
    rw [le_div_iff₀ (by positivity)] at this
    linarith [z.Ks]
  have b2 : h*ρ/(8*K)/((L:ℝ)-K) ≤ h*1/(8*K)/((L:ℝ)/2) := by
    have hρ1 : ρ ≤ 1 := by linarith
    gcongr
  have b3 : 0 ≤ h*ρ/(8*K)/((L:ℝ)-K) := div_nonneg (by positivity) (by linarith)
  calc _ ≤ ℓ*(h*1/(8*K)/((L:ℝ)/2)) := mul_le_mul hH b2 b3 hl.le
    _ = ℓ*(h/K)/(4*L) := by field_simp; ring
    _ ≤ ℓ*(1/ℓ^8)/(4*(s^2/(2*ℓ))) := by gcongr
    _ = 1/(2*ℓ^6)*(1/s^2) := by field_simp; ring
    _ ≤ 1*(1/s^2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_le_one (by positivity)]
        have := one_le_pow₀ (n:=6) (show 1 ≤ ℓ by linarith)
        linarith
    _ = _ := one_mul _

/-- Welfare of the other names. -/
theorem crumb_small (hH : H h ≤ ℓ) {o : ℕ} (ho : ((L+o:ℕ):ℝ) = s^2) :
    1/((h+o:ℕ):ℝ) + veilCrumb L K h o (h*ρ/(8*K)) ≤ 11/s^2 := by
  have hK := z.Kpos
  have hh := z.hpos
  have hs := z.s0
  have hl1 := z.l0
  have hs2 : (0:ℝ) < s^2 := by positivity
  have hL2 : (L:ℝ) ≤ s^2/2 := z.L2.trans (div_le_div_of_nonneg_left hs2.le (by norm_num) (by linarith))
  have ho2 : s^2/2 ≤ o := by push_cast at ho; linarith
  have hK2 : 2 ≤ (K:ℝ) := by
    have := z.Ks
    have := z.small (n:=0) (by norm_num)
    rw [pow_zero] at this
    linarith
  have hLK : (L:ℝ)/2 ≤ (L:ℝ)-K := by linarith [z.gap.1,Nat.cast_nonneg (α:=ℝ) d]
  have hL0 : (0:ℝ) < L := lt_of_lt_of_le (by have := z.lpos; positivity) z.L1
  have hhK : (h:ℝ) ≤ K := by linarith [z.Ks,z.hsmall]
  have hhL : (h:ℝ) ≤ L := by linarith
  have t2 : 1/((h+o:ℕ):ℝ) ≤ 2/s^2 := by
    have h1 : s^2/2 ≤ ((h+o:ℕ):ℝ) := by push_cast; linarith
    calc _ ≤ 1/(s^2/2) := one_div_le_one_div_of_le (by positivity) h1
      _ = _ := by field_simp
  have i1 : 1/((K:ℝ)-1) ≤ 1/((K:ℝ)/2) := one_div_le_one_div_of_le (by positivity) (by linarith)
  have i2 : 1/((L:ℝ)-K) ≤ 1/((L:ℝ)/2) := one_div_le_one_div_of_le (by positivity) hLK
  have i3 : 0 ≤ 1/((K:ℝ)-1)+1/((L:ℝ)-K) := by
    have : (0:ℝ) < (K:ℝ)-1 := by linarith
    have : (0:ℝ) < (L:ℝ)-K := by linarith
    positivity
  have a1 : (h:ℝ)/((h+o:ℕ):ℝ)*(1/((K:ℝ)-1)+1/((L:ℝ)-K)) ≤ 8/s^2 := by
    calc _ = h*(1/((h+o:ℕ):ℝ))*(1/((K:ℝ)-1)+1/((L:ℝ)-K)) := by ring
      _ ≤ h*(2/s^2)*(1/((K:ℝ)/2)+1/((L:ℝ)/2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left t2 hh.le) (add_le_add i1 i2) i3 (by positivity)
      _ = 4/s^2*(h/K)+4/s^2*(h/L) := by field_simp; ring
      _ ≤ 4/s^2*1+4/s^2*1 := by
          gcongr
          · exact (div_le_one hK).mpr hhK
          · exact (div_le_one hL0).mpr hhL
      _ = _ := by ring
  have a2 := z.mark_term hH
  unfold veilCrumb
  calc _ ≤ 2/s^2+(8/s^2+1/s^2) := add_le_add t2 (add_le_add a1 a2)
    _ = _ := by ring

/-- Welfare of the distinguished name. -/
theorem worth_size (h1 : ℓ/4 ≤ H h) (h2 : H h ≤ ℓ) :
    β/(256*s) ≤ ρ*H h/(8*K)*8 ∧ 12*(ρ*H h/(8*K))/K ≤ 1/s^2 := by
  have hr := z.r0
  have hK := z.Kpos
  have hs := z.s0
  have hl := z.lpos
  have hb : 0 < β := by linarith [z.b1]
  have hK2 := z.K2
  have hHp : 0 < H h := by linarith
  constructor
  · have h3 : β^2/128 ≤ ρ*H h := by
      calc β^2/128 = β^2/(32*ℓ)*(ℓ/4) := by field_simp; ring
        _ ≤ _ := mul_le_mul z.r1 h1 (by positivity) hr.le
    calc β/(256*s) = β^2/128/(8*(2*(s*β)))*8 := by field_simp; ring
      _ ≤ _ := by gcongr
  · have h3 : ρ*H h ≤ β^2/16 := by
      calc ρ*H h ≤ β^2/(16*ℓ)*ℓ := mul_le_mul z.r2 h2 hHp.le (by positivity)
        _ = _ := by field_simp
    have h4 : (s*β)^2 ≤ (K:ℝ)^2 := pow_le_pow_left₀ (by positivity) z.K1 2
    calc _ ≤ 12*(β^2/16/(8*K))/K := by gcongr
      _ = 12*β^2/(128*K^2) := by field_simp; ring
      _ ≤ 12*β^2/(128*(s*β)^2) := by gcongr
      _ = 12/128*(1/s^2) := by field_simp
      _ ≤ _ := by
          have : 0 ≤ 1/s^2 := by positivity
          linarith

/-- The bound for these sizes. -/
theorem lower (hN : N = T*d) (hT : 1 ≤ T) (hρ : ∃ q : ℚ, (q:ℝ) = ρ) (hm : exp ℓ = s^2) {o : ℕ}
    (ho : ((L+o:ℕ):ℝ) = s^2) :
    s*β ≤ 100000*distortion T (L+o) (perDraw d) := by
  have hr := z.r0
  have hK := z.Kpos
  have hh := z.hpos
  have hs := z.s0
  have hl1 := z.l0
  have hb : 0 < β := by linarith [z.b1]
  have hTN : (T:ℝ) ≤ N := by
    rw [hN]; exact_mod_cast Nat.le_mul_of_pos_right T z.d1
  have hx1 := Nat.le_ceil (4*((N:ℝ)*ρ)+2*ℓ)
  have hx2 := (Nat.ceil_lt_add_one (show 0 ≤ 4*((N:ℝ)*ρ)+2*ℓ by positivity)).le
  set x := ⌈4*((N:ℝ)*ρ)+2*ℓ⌉₊
  have ht := z.thin hN hx2
  have hz := z.dilute
  obtain ⟨w,hw,hw1⟩ := z.twice_small hN hTN
  have hw0 := z.hidden_small hN hTN hx1 hm
  obtain ⟨hgap,hdl⟩ := z.gap
  have hLb := z.Lbig
  have hsl : 0 < s*ℓ := by positivity
  have hdL : d < L-K := by
    have : (d:ℝ) < ((L-K:ℕ):ℝ) := by rw [z.sub]; linarith
    exact_mod_cast this
  have hNL : h+T*d < L := by
    have h1 : s ≤ s*ℓ := le_mul_of_one_le_right hs.le (by linarith)
    have : (h:ℝ)+N < L := by linarith [z.N1,z.hsmall]
    rw [← hN]; exact_mod_cast this
  have he0 : 0 ≤ exception L K T d x (h*ρ/(8*K)) ρ w := by
    have g1 : (0:ℝ) < ((L-K:ℕ):ℝ)-d := by rw [z.sub]; linarith
    unfold exception; positivity
  have he : K*exception L K T d x (h*ρ/(8*K)) ρ w ≤ 2 := by
    unfold exception; rw [mul_add]; linarith
  obtain ⟨hbN,hκ⟩ := z.factor hN hx2 he0 he
  have hrat : ∃ q : ℚ, (q:ℝ) = h*ρ/(8*K) := by
    obtain ⟨q,hq⟩ := hρ
    exact ⟨h*q/(8*K),by push_cast; rw [hq]⟩
  have hc : Closed (perDraw (T:=T) (m:=L+o) d) := closed_perDraw d
  have h0 : perDraw (T:=T) (m:=L+o) d fun _ => ∅ := fun j => by simp
  have key := veil_lower (T:=T) (o:=o) (limit:=perDraw d) hz hrat hρ (κ:=12) (by norm_num) h0
    fun r => (veil_tree ht hc (fun R hR => hR) hdL hNL (by linarith) hw r).trans
      (mul_le_mul_of_nonneg_left hκ (Nat.cast_nonneg _))
  have hD := distortion_nonneg T (L+o) (perDraw d)
  set D := distortion T (L+o) (perDraw d)
  have eg : h*ρ/(8*K)/h*H h = ρ*H h/(8*K) := by field_simp
  rw [eg] at key
  obtain ⟨hH1,hH2⟩ := z.harmonic_size hm
  obtain ⟨hg1,t1⟩ := z.worth_size hH1 hH2
  have t2 := z.crumb_small hH2 ho
  have h6 : ρ*H h/(8*K) ≤ D*(12/s^2) := by
    refine key.trans (mul_le_mul_of_nonneg_left ?_ hD)
    have : (12:ℝ)/s^2 = 1/s^2+11/s^2 := by ring
    linarith
  have h7 : β/(256*s) ≤ D*(96/s^2) := by
    have : D*(96/s^2) = D*(12/s^2)*8 := by ring
    linarith
  have h8 : β/(256*s)*(256*s^2) ≤ D*(96/s^2)*(256*s^2) :=
    mul_le_mul_of_nonneg_right h7 (by positivity)
  have e1 : β/(256*s)*(256*s^2) = s*β := by field_simp
  have e2 : D*(96/s^2)*(256*s^2) = 24576*D := by field_simp; ring
  rw [e1,e2] at h8
  linarith

end Sized

/-- Lower bound for draws with a separate limit, in explicit form. -/
theorem scale_lower (hs : Scale m T d s ℓ β) : s*β ≤ 100000*drawCost m T d := by
  have hl := hs.big
  have hl0 : 0 < ℓ := by linarith
  have h0 : 0 < s := lt_of_lt_of_le (by positivity) hs.far
  have hb : 0 < β := by linarith [hs.one]
  have hm : (0:ℝ) < m := by rw [← hs.root]; positivity
  obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (show β^2/(32*ℓ) < β^2/(16*ℓ) from
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith))
  have z := hs.sized h0 hq1.le hq2.le
  have hL : poolSize m ≤ m := by
    have h1 := z.L2
    rw [hs.root] at h1
    have : (poolSize m:ℝ) ≤ m := h1.trans (div_le_self hm.le (by linarith))
    exact_mod_cast this
  obtain ⟨o,ho⟩ := Nat.exists_eq_add_of_le hL
  have := z.lower rfl hs.draws ⟨q,rfl⟩ (by rw [hs.logm,exp_log hm,hs.root]) (o:=o)
    (by rw [← ho,hs.root])
  rw [← ho] at this
  exact this

#print axioms JointRanks.Rare.scale_lower
end JointRanks.Rare
