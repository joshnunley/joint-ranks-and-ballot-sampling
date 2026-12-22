import DiluteTree
import ScarceLower

/-! Sizes for the election with a less frequent group, and the error terms. -/
noncomputable section
namespace JointRanks.Rare
open Finset Real JointRanks.Reading

/-- The regime in which the group is used at a small fraction of the positions. -/
structure Scale (m T d : ℕ) (s ℓ β : ℝ) : Prop where
  root : s^2 = m
  logm : ℓ = log m
  big : 1000 ≤ ℓ
  far : ℓ^20 ≤ s
  one : 1 ≤ β
  cap : β^2 ≤ ℓ
  draws : 1 ≤ T
  ranks : 1 ≤ d
  reads : (T:ℝ)*(d:ℝ)^2*β^3 ≤ s*ℓ^2
  few : (T:ℝ) ≤ s*β

/-- Group, prefix and pool sizes with the common fraction ρ. -/
structure Sized (s ℓ β : ℝ) (L K h N d : ℕ) (ρ : ℝ) : Prop where
  s0 : 0 < s
  l0 : 1000 ≤ ℓ
  far : ℓ^20 ≤ s
  b1 : 1 ≤ β
  b2 : β^2 ≤ ℓ
  K1 : s*β ≤ K
  K2 : (K:ℝ) ≤ 2*(s*β)
  h0 : 0 < h
  h1 : s/(2*ℓ^8) ≤ h
  h2 : (h:ℝ) ≤ s/ℓ^8
  L1 : s^2/(2*ℓ) ≤ L
  L2 : (L:ℝ) ≤ s^2/ℓ
  d1 : 1 ≤ d
  dN : d ≤ N
  N1 : (N:ℝ) ≤ s*ℓ
  N2 : (N:ℝ)*d ≤ s*ℓ^2
  r1 : β^2/(32*ℓ) ≤ ρ
  r2 : ρ ≤ β^2/(16*ℓ)
  c1 : (N:ℝ)*ρ ≤ K/16
  c2 : (N:ℝ)*d*ρ^2 ≤ K/256

variable {s ℓ β ρ : ℝ} {L K h N d T m : ℕ}

theorem Scale.sized (hs : Scale m T d s ℓ β) (h0 : 0 < s) (r1 : β^2/(32*ℓ) ≤ ρ)
    (r2 : ρ ≤ β^2/(16*ℓ)) :
    Sized s ℓ β (poolSize m) ⌈s*β⌉₊ ⌊s/ℓ^8⌋₊ (T*d) d ρ := by
  have hl := hs.big
  have hl0 : 0 < ℓ := by linarith
  have hb := hs.one
  have hb0 : 0 < β := by linarith
  have hf := hs.far
  have hT : (1:ℝ) ≤ T := by exact_mod_cast hs.draws
  have hd : (1:ℝ) ≤ d := by exact_mod_cast hs.ranks
  have hr0 : 0 ≤ ρ := le_trans (by positivity) r1
  have hl1 : 1 ≤ ℓ := by linarith
  have e1 : 2 ≤ s/ℓ^8 := by
    rw [le_div_iff₀ (by positivity)]
    calc 2*ℓ^8 ≤ ℓ^12*ℓ^8 := by
          gcongr
          calc (2:ℝ) ≤ ℓ := by linarith
            _ ≤ ℓ^12 := le_self_pow₀ hl1 (by norm_num)
      _ = ℓ^20 := by ring
      _ ≤ s := hf
  have e2 : 1 ≤ s := (one_le_pow₀ hl1).trans hf
  have e3 : 2 ≤ s^2/ℓ := by
    rw [le_div_iff₀ hl0]
    calc 2*ℓ ≤ ℓ^20*1 := by
          rw [mul_one,show ℓ^20 = ℓ^19*ℓ by ring]
          gcongr
          exact (by linarith : (2:ℝ) ≤ ℓ).trans (le_self_pow₀ hl1 (by norm_num))
      _ ≤ s*s := mul_le_mul hf e2 (by norm_num) h0.le
      _ = _ := (sq s).symm
  have e4 : (T:ℝ)*d*β ≤ s*ℓ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine le_of_mul_le_mul_right ?_ hb0
    calc ((T:ℝ)*d*β)^2*β = T*(T*(d:ℝ)^2*β^3) := by ring
      _ ≤ (s*β)*(s*ℓ^2) := mul_le_mul hs.few hs.reads (by positivity) (by positivity)
      _ = _ := by ring
  have k1 : s*β ≤ ⌈s*β⌉₊ := Nat.le_ceil _
  have hpool : poolSize m = ⌊s^2/ℓ⌋₊ := by unfold poolSize; rw [hs.root,hs.logm]
  have g1 := Nat.lt_floor_add_one (s/ℓ^8)
  have g2 := Nat.lt_floor_add_one (s^2/ℓ)
  have half8 : s/(2*ℓ^8) = s/ℓ^8/2 := by field_simp
  have halfL : s^2/(2*ℓ) = s^2/ℓ/2 := by field_simp
  refine ⟨h0,hl,hf,hb,hs.cap,k1,?_,Nat.floor_pos.mpr (by linarith),by rw [half8]; linarith,
    Nat.floor_le (by positivity),by rw [hpool,halfL]; linarith,
    by rw [hpool]; exact Nat.floor_le (by positivity),hs.ranks,Nat.le_mul_of_pos_left d hs.draws,
    ?_,?_,r1,r2,?_,?_⟩
  · have := (Nat.ceil_lt_add_one (show 0 ≤ s*β by positivity)).le
    nlinarith
  · push_cast
    exact (le_mul_of_one_le_right (by positivity) hb).trans e4
  · push_cast
    calc (T:ℝ)*d*d = T*(d:ℝ)^2*1 := by ring
      _ ≤ T*(d:ℝ)^2*β^3 := by gcongr; exact one_le_pow₀ hb
      _ ≤ _ := hs.reads
  · push_cast
    calc (T:ℝ)*d*ρ ≤ T*d*(β^2/(16*ℓ)) := by gcongr
      _ = (T*d*β)*(β/(16*ℓ)) := by ring
      _ ≤ (s*ℓ)*(β/(16*ℓ)) := by gcongr
      _ = s*β/16 := by field_simp
      _ ≤ _ := by linarith
  · push_cast
    calc (T:ℝ)*d*d*ρ^2 ≤ T*d*d*(β^2/(16*ℓ))^2 := by gcongr
      _ = (T*(d:ℝ)^2*β^3)*(β/(256*ℓ^2)) := by field_simp; ring
      _ ≤ (s*ℓ^2)*(β/(256*ℓ^2)) := mul_le_mul_of_nonneg_right hs.reads (by positivity)
      _ = s*β/256 := by field_simp
      _ ≤ _ := by linarith

namespace Sized
variable (z : Sized s ℓ β L K h N d ρ)
include z

theorem lpos : 0 < ℓ := by linarith [z.l0]
theorem bl : β ≤ ℓ := (le_self_pow₀ z.b1 (by norm_num)).trans z.b2
theorem Kpos : (0:ℝ) < K := (mul_pos z.s0 (by linarith [z.b1])).trans_le z.K1
theorem Ks : s ≤ K := (le_mul_of_one_le_right z.s0.le z.b1).trans z.K1
theorem Npos : (0:ℝ) < N := Nat.cast_pos.mpr (lt_of_lt_of_le z.d1 z.dN)
theorem hpos : (0:ℝ) < h := Nat.cast_pos.mpr z.h0
theorem r0 : 0 < ρ := by
  have := z.lpos; have := z.b1
  exact lt_of_lt_of_le (by positivity) z.r1
theorem r16 : ρ ≤ 1/16 := by
  refine z.r2.trans ?_
  rw [div_le_div_iff₀ (by linarith [z.lpos]) (by norm_num)]
  linarith [z.b2]

/-- Powers of the logarithm are negligible against the root. -/
theorem small {n : ℕ} (hn : n < 20) : 1000*ℓ^n ≤ s := by
  have h1 : 1 ≤ ℓ := by linarith [z.l0]
  calc 1000*ℓ^n ≤ ℓ*ℓ^n := mul_le_mul_of_nonneg_right z.l0 (by have := z.lpos; positivity)
    _ = ℓ^(n+1) := by ring
    _ ≤ ℓ^20 := pow_le_pow_right₀ h1 (by omega)
    _ ≤ s := z.far

theorem hsmall : (h:ℝ) ≤ s/1000 := by
  have h1 : 1 ≤ ℓ := by linarith [z.l0]
  refine z.h2.trans (div_le_div_of_nonneg_left z.s0.le (by norm_num) ?_)
  exact z.l0.trans (le_self_pow₀ h1 (by norm_num))

theorem Lbig : 1000*(s*ℓ) ≤ L := by
  refine le_trans ?_ z.L1
  have h0 := z.lpos
  rw [le_div_iff₀ (by positivity)]
  have h1 := z.small (n:=3) (by norm_num)
  have h2 := z.l0
  calc 1000*(s*ℓ)*(2*ℓ) = s*(1000*(2*ℓ^2)) := by ring
    _ ≤ s*(1000*(ℓ*ℓ^2)) := by have := z.s0; gcongr; linarith
    _ = s*(1000*ℓ^3) := by ring
    _ ≤ s*s := mul_le_mul_of_nonneg_left h1 z.s0.le
    _ = _ := (sq s).symm

theorem Kl : (K:ℝ) ≤ 2*(s*ℓ) := z.K2.trans (by have := z.s0; have := z.bl; gcongr)

theorem gap : (L:ℝ)/2 ≤ (L:ℝ)-K-d ∧ (d:ℝ) ≤ s*ℓ := by
  have h1 := z.Lbig
  have h2 := z.Kl
  have h3 : (d:ℝ) ≤ s*ℓ := (Nat.cast_le.mpr z.dN).trans z.N1
  have h4 : 0 < s*ℓ := mul_pos z.s0 z.lpos
  exact ⟨by linarith,h3⟩

theorem KL : K ≤ L := by
  have h1 := z.gap.1
  have : (K:ℝ) ≤ L := by
    have := Nat.cast_nonneg (α:=ℝ) d; have := Nat.cast_nonneg (α:=ℝ) L; linarith
  exact_mod_cast this

theorem sub : ((L-K:ℕ):ℝ) = (L:ℝ)-K := Nat.cast_sub z.KL

/-- The ranks read on a draw, times the logarithm, are few. -/
theorem dl : (d:ℝ)*ℓ ≤ K/1000 := by
  have h0 := z.lpos
  have h1 : (d:ℝ)*ℓ ≤ s/1000 := by
    refine le_of_sq_le_sq ?_ (by have := z.s0; positivity)
    have h2 : (d:ℝ)*d ≤ s*ℓ^2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z.dN) (Nat.cast_nonneg _)).trans z.N2
    have h3 := z.small (n:=6) (by norm_num)
    have h4 : 1000*ℓ^4 ≤ ℓ^6/1000 := by
      have h5 : (1000:ℝ)^2 ≤ ℓ^2 := pow_le_pow_left₀ (by norm_num) z.l0 2
      have h6 : 0 ≤ ℓ^4 := by positivity
      nlinarith
    calc ((d:ℝ)*ℓ)^2 = (d*d)*ℓ^2 := by ring
      _ ≤ (s*ℓ^2)*ℓ^2 := by gcongr
      _ = s*ℓ^4 := by ring
      _ ≤ s*(s/1000^2) := by
          refine mul_le_mul_of_nonneg_left ?_ z.s0.le
          rw [le_div_iff₀ (by norm_num)]
          nlinarith
      _ = _ := by ring
  linarith [z.Ks]

theorem dilute : Dilute L K h (h*ρ/(8*K)) ρ := by
  have h1 := z.hsmall
  have h2 := z.Ks
  have h3 := z.s0
  have hK := z.Kpos
  have hr := z.r0
  have hr1 := z.r16
  have h4 : (h:ℝ) < K := by linarith
  have h5 := z.gap
  have h6 := z.Lbig
  have h7 : 1 ≤ ℓ := by linarith [z.l0]
  refine ⟨z.h0,by exact_mod_cast h4,?_,by positivity,?_,hr.le,by linarith⟩
  · have h8 := z.Kl
    have : s ≤ s*ℓ := le_mul_of_one_le_right h3.le h7
    have : (h:ℝ)+K ≤ L := by linarith
    exact_mod_cast this
  · rw [div_le_one (by positivity)]
    have := z.hpos
    nlinarith

theorem p_le : h*ρ/(8*K) ≤ ρ/8 := by
  have hK := z.Kpos
  have h4 : (h:ℝ) ≤ K := by linarith [z.hsmall,z.Ks,z.s0]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have := z.r0
  nlinarith

/-- Number of hidden names allowed. -/
theorem count {x y : ℕ} (hx : (x:ℝ) ≤ 4*(N*ρ)+2*ℓ+1) (hy : (y:ℝ) ≤ 2*(N*ρ)+1) :
    ((x:ℝ)+1+y)*(2*(d*ρ)+1) ≤ 45/100*K ∧ (x:ℝ)+1+y ≤ 45/100*K := by
  have hr := z.r0.le
  have hr1 := z.r16
  have h1 := z.c1
  have h2 := z.c2
  have h3 := z.dl
  have hd : (1:ℝ) ≤ d := by exact_mod_cast z.d1
  have hl := z.l0
  have h4 : (x:ℝ)+1+y ≤ 6*(N*ρ)+3*ℓ := by linarith
  have h5 : 0 ≤ (d:ℝ)*ρ := by positivity
  have h6 : (d:ℝ)*ρ ≤ d/16 := by nlinarith
  have h7 : 0 ≤ (d:ℝ)*ℓ := by positivity
  have h8 : ℓ ≤ d*ℓ := le_mul_of_one_le_left (by linarith) hd
  have h9 : ((x:ℝ)+1+y)*(2*(d*ρ)+1) ≤ 45/100*K := by
    calc _ ≤ (6*(N*ρ)+3*ℓ)*(2*(d*ρ)+1) := mul_le_mul_of_nonneg_right h4 (by linarith)
      _ = 12*(N*d*ρ^2)+6*(N*ρ)+6*(d*ρ)*ℓ+3*ℓ := by ring
      _ ≤ 12*(K/256)+6*(K/16)+6*(d/16)*ℓ+3*(d*ℓ) := by gcongr
      _ = 12*(K/256)+6*(K/16)+(6/16+3)*(d*ℓ) := by ring
      _ ≤ _ := by linarith [z.Kpos]
  refine ⟨h9,le_trans ?_ h9⟩
  exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem thin {x : ℕ} (hN : N = T*d) (hx : (x:ℝ) ≤ 4*(N*ρ)+2*ℓ+1) :
    Thin L K h T d x (h*ρ/(8*K)) ρ := by
  have hr := z.r0
  have hr1 := z.r16
  have hK := z.Kpos
  have hh := z.hpos
  have hg := z.gap
  have hL : (0:ℝ) < L := by have := z.Lbig; have := mul_pos z.s0 z.lpos; linarith
  set y := ⌈2*((N:ℝ)*ρ)⌉₊
  have hy : (y:ℝ) ≤ 2*(N*ρ)+1 := (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨g1,g2⟩ := z.count hx hy
  have hxy : x+1+y ≤ K := by
    have : (x:ℝ)+1+y ≤ K := by linarith
    exact_mod_cast this
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hM : (0:ℝ) < (L:ℝ)-K := by linarith
  have hdL : (d:ℝ) ≤ (L:ℝ)-K := by linarith
  refine ⟨z.dilute,?_,by omega,by linarith,?_,?_⟩
  · have : (d:ℝ) ≤ ((L-K:ℕ):ℝ) := by rw [z.sub]; exact hdL
    exact_mod_cast this
  · have h1 := z.p_le
    have e1 : 4*(h*ρ/(8*K))*K = h*ρ*(1/2) := by field_simp; ring
    rw [e1]
    have : 0 ≤ (h:ℝ)*ρ := by positivity
    nlinarith
  · set e := ((x:ℝ)+1+y)/K + d/((L:ℝ)-K)
    have e0 : 0 ≤ e := by positivity
    have q1 : (d:ℝ)*(2*(d*ρ)+1)/((L:ℝ)-K) ≤ 1/100 := by
      rw [div_le_div_iff₀ hM (by norm_num)]
      have h1 : (d:ℝ)*d ≤ s*ℓ^2 :=
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z.dN) (Nat.cast_nonneg _)).trans z.N2
      have hd1 : (1:ℝ) ≤ d := by exact_mod_cast z.d1
      have h2 : (d:ℝ)*(2*(d*ρ)+1) ≤ 2*(d*d) := by nlinarith
      have h3 : 2*(s*ℓ^2)*100 ≤ L/2 := by
        have h4 := z.L1
        have h5 := z.small (n:=4) (by norm_num)
        have h0 := z.lpos
        have h6 : 400*(s*ℓ^2) ≤ s^2/(2*ℓ) := by
          rw [le_div_iff₀ (by positivity)]
          have h7 : ℓ^3 ≤ ℓ^4 := pow_le_pow_right₀ (by linarith [z.l0]) (by norm_num)
          calc 400*(s*ℓ^2)*(2*ℓ) = s*(800*ℓ^3) := by ring
            _ ≤ s*s := mul_le_mul_of_nonneg_left (by nlinarith) z.s0.le
            _ = _ := (sq s).symm
        linarith
      linarith
    have q2 : (2*(d*ρ)+1)*e ≤ 46/100 := by
      have : (2*(d*ρ)+1)*e = ((x:ℝ)+1+y)*(2*(d*ρ)+1)/K + (d:ℝ)*(2*(d*ρ)+1)/((L:ℝ)-K) := by
        unfold e; ring
      rw [this]
      have : ((x:ℝ)+1+y)*(2*(d*ρ)+1)/K ≤ 45/100 := by rw [div_le_iff₀ hK]; exact g1
      linarith
    have q3 : e ≤ 46/100 := le_trans (le_mul_of_one_le_left e0 (by nlinarith)) q2
    set Y := ⌈2*((d:ℝ)*ρ)⌉₊
    have hY : (Y:ℝ) ≤ 2*(d*ρ)+1 := (Nat.ceil_lt_add_one (by positivity)).le
    refine ⟨1-e,Y,y,by omega,by linarith,by linarith,?_,?_,Nat.le_ceil _,?_⟩
    · rw [z.sub,Nat.cast_sub (by omega)]
      push_cast
      have : (1-e)*(K*((L:ℝ)-K)) = ((L:ℝ)-K-d)*((K:ℝ)-(x+1)-y) - d*(x+1+y) := by
        unfold e; field_simp; ring
      rw [this]
      have : 0 ≤ (d:ℝ)*(x+1+y) := by positivity
      linarith
    · have h1 := one_add_mul_le_pow (show (-2:ℝ) ≤ -e by linarith) Y
      have h2 : (Y:ℝ)*e ≤ 46/100 := (mul_le_mul_of_nonneg_right hY e0).trans q2
      rw [← sub_eq_add_neg] at h1
      linarith
    · rw [← hN]; exact Nat.le_ceil _

#print axioms JointRanks.Rare.Sized.thin
end Sized
end JointRanks.Rare
