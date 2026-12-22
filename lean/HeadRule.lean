import BudgetLimits
import OnlineRule

/-! The online rule on the first J positions, as a cover of the first J ranks.
Later ranks are left to other rules. -/
noncomputable section
namespace JointRanks
open Finset Real

section shortfall
variable {m J : ℕ} [NeZero m] {η l : ℝ} {Ω A : Type}
    [Fintype Ω] [Nonempty Ω] [Fintype A] [Nonempty A]
    {b : Ω → Fin m ≃ A} {p : Ω → ℝ} {u : Ω → A → ℝ}

omit [Nonempty A] in
theorem head_shortfall {B : Fin m ≃ A} {v y : A → ℝ} (hu : agrees B v) (hy : ∀ i, 0 ≤ y i) (a : A) :
    (if (B.symm a).val < J then v a else 0) - ∑ i, y i * v i ≤ sampleCharge J B y a := by
  split
  · rename_i h
    rw [sample_inside y a h]
    exact ballot_shortfall hu hy a
  · rename_i h
    rw [sample_outside y a h,zero_sub]
    exact neg_nonpos.mpr (sum_nonneg fun i _ => mul_nonneg (hy i) (hu.1 i))

/-- Mean utility of a at the first J ranks. -/
def headMean (J : ℕ) (b : Ω → Fin m ≃ A) (p : Ω → ℝ) (u : Ω → A → ℝ) (a : A) : ℝ :=
  ∑ ω, p ω * if ((b ω).symm a).val < J then u ω a else 0

omit [Nonempty Ω] [Nonempty A] in
theorem head_fresh (hp : ∀ ω, 0 ≤ p ω) (hu : ∀ ω, agrees (b ω) (u ω)) (y : A → ℝ)
    (hy : ∀ i, 0 ≤ y i) (a : A) :
    headMean J b p u a - ∑ i, y i * avg p u i ≤ ∑ ω, p ω * sampleCharge J (b ω) y a := by
  have h := sum_le_sum (s:=univ) fun ω _ =>
    mul_le_mul_of_nonneg_left (head_shortfall (J:=J) (hu ω) hy a) (hp ω)
  simp only [mul_sub,sum_sub_distrib] at h
  rw [avg_exchange]
  exact h

theorem head_induction (hl : 0 < l) (hη : 0 < η) (h1 : η ≤ 1) (hJ : J ≤ m)
    (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hu : ∀ ω, agrees (b ω) (u ω)) (t : ℕ) (q : A → ℝ) (a : A) :
    l*q a + t * (l*η*headMean J b p u a - η*sampleValue η 1 J) ≤
      capital 1 l q + l + l*η*forecast b p J η l t q (avg p u) := by
  induction t generalizing q with
  | zero =>
    simpa [forecast,draws,earned,accumulated] using capital_lower zero_le_one hl q a
  | succ t ih =>
    let y := predict 1 l q
    let z (ω) := sampleCharge J (b ω) y a
    let A₀ := l*η*headMean J b p u a - η*sampleValue η 1 J
    let F (ω) := forecast b p J η l t (advance J η l q (b ω)) (avg p u)
    have hx (ω) : l*q a + l*η*z ω + t*A₀ ≤
        capital 1 l q + η*sampleValue η 1 J + l + l*η*F ω := by
      have hi := ih (advance J η l q (b ω))
      have hc := draw_cost hl hη h1 hJ q (b ω)
      change l*(q a + η*z ω) + t*A₀ ≤
        capital 1 l (advance J η l q (b ω)) + l + l*η*F ω at hi
      linarith only [hi,hc]
    have hx' (ω) : p ω * (l*q a+t*A₀) + l*η*(p ω*z ω) ≤
        p ω * (capital 1 l q + η*sampleValue η 1 J + l) + l*η*(p ω*F ω) := by
      linarith only [mul_le_mul_of_nonneg_left (hx ω) (hp ω)]
    have he := sum_le_sum (s:=univ) (fun ω _ => hx' ω)
    rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,
      hs,one_mul,one_mul] at he
    have hw : headMean J b p u a - (∑ i, y i * avg p u i) ≤ ∑ ω, p ω * z ω :=
      head_fresh hp hu y (selection zero_le_one hl q).1 a
    rw [forecast_step hs,Nat.cast_add,Nat.cast_one]
    change l*q a + ((t:ℝ)+1)*A₀ ≤ capital 1 l q + l +
      l*η*((∑ i, y i * avg p u i) + ∑ ω, p ω * F ω)
    unfold A₀ at he ⊢
    linarith only [he,mul_le_mul_of_nonneg_left hw (mul_pos hl hη).le]

def headPadding (η l : ℝ) (J T : ℕ) := sampleValue η 1 J / l + 1/((T:ℝ)*η)

theorem head_bound (hl : 0 < l) (hη : 0 < η) (h1 : η ≤ 1) (hJ : J ≤ m)
    {T : ℕ} (ht : 0 < T) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hu : ∀ ω, agrees (b ω) (u ω)) (a : A) :
    headMean J b p u a ≤ forecast b p J η l T 0 (avg p u)/T + headPadding η l J T := by
  have he := head_induction hl hη h1 hJ hp hs hu T 0 a
  have h0 := capital_zero (A:=A) zero_le_one hl
  change capital 1 l (0 : A → ℝ) ≤ 0 at h0
  have hT : 0 < (T:ℝ) := by positivity
  have h : (T:ℝ) * l * η * headMean J b p u a ≤
      l*η*forecast b p J η l T 0 (avg p u) + (T:ℝ)*η*sampleValue η 1 J + l := by
    simp only [Pi.zero_apply,mul_zero,zero_add] at he
    linarith only [he,h0]
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos hT hl) hη)).mp
  apply h.trans
  unfold headPadding
  exact le_of_eq (by field_simp; ring)

end shortfall

section lottery
variable {m J T : ℕ} [NeZero m] {η l : ℝ} {Ω : Type}
    [Fintype Ω] [Nonempty Ω] {b : Ω → Equiv.Perm (Fin m)}
    {p : Ω → ℝ} {u : Ω → Fin m → ℝ}

def headPrice (m J T : ℕ) (η l : ℝ) := l + m * headPadding η l J T

def headLottery (J T : ℕ) (η l : ℝ) (s : ℕ → Equiv.Perm (Fin m)) (i : Fin m) :=
  (accumulated J η l T 0 s i / (T:ℝ) + headPadding η l J T) / headPrice m J T η l

theorem headLottery_reads (η l : ℝ) (s s' : ℕ → Equiv.Perm (Fin m))
    (h : ∀ k < T, ∀ i : Fin m, i.val < J → s k i = s' k i) :
    headLottery J T η l s = headLottery J T η l s' := by
  funext i
  rw [headLottery,headLottery,reads_prefix η l T 0 s s' h]

theorem headLottery_normalized (hl : 0 < l) (ht : 0 < T)
    (hβ : 0 ≤ headPadding η l J T) (s : ℕ → Equiv.Perm (Fin m)) :
    Reading.lottery (headLottery J T η l s) := by
  have hP : 0 < headPrice m J T η l := by unfold headPrice; positivity
  obtain ⟨hn,he⟩ := accumulated_mass hl J η T 0 s
  refine ⟨fun i => div_nonneg (add_nonneg (div_nonneg (hn i) (by positivity)) hβ) hP.le,?_⟩
  unfold headLottery
  rw [← sum_div,sum_add_distrib,← sum_div,he,mul_div_cancel_left₀ _ (by positivity),
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact div_self hP.ne'

theorem head_welfare (hl : 0 < l) (hη : 0 < η) (h1 : η ≤ 1)
    (hJ : J ≤ m) (ht : 0 < T) (hβ : 0 ≤ headPadding η l J T)
    (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1)
    (hu : ∀ ω, agrees (b ω) (u ω)) (a : Fin m) :
    headMean J b p u a ≤ headPrice m J T η l *
      draws p T (fun ds => ∑ i, headLottery J T η l (b ∘ ds) i * avg p u i) := by
  have hw : ∑ i, avg p u i = 1 := by
    unfold avg
    rw [sum_comm]
    simp only [← mul_sum,fun ω => (hu ω).2.1,mul_one,hs]
  have hP : 0 < headPrice m J T η l := by unfold headPrice; positivity
  have hf (ds) : headPrice m J T η l *
      (∑ i, headLottery J T η l (b ∘ ds) i * avg p u i) + 0 =
      (1/T)*earned J η l T 0 (avg p u) (b ∘ ds) + headPadding η l J T := by
    unfold headLottery earned
    simp only [div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,← mul_sum,hw,
      mul_one,mul_div_cancel₀ _ hP.ne',add_zero]
    ring
  apply (head_bound hl hη h1 hJ ht hp hs hu a).trans
  rw [← add_zero (headPrice m J T η l * draws p T _),← draws_affine hs]
  simp_rw [hf]
  rw [draws_affine hs]
  unfold forecast
  exact le_of_eq (by ring)

end lottery

theorem draws_extra {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} (hs : ∑ ω, p ω = 1) (e S : ℕ)
    (f : (ℕ → Ω) → ℝ) (hf : ∀ s s', (∀ k < S, s k = s' k) → f s = f s') :
    draws p (S+e) f = draws p S f := by
  induction S generalizing f with
  | zero =>
    have h := draws_affine hs e f 0 (f fun _ => Classical.arbitrary Ω)
    simp only [zero_mul,zero_add] at h
    rw [Nat.zero_add,show f = fun _ => f fun _ => Classical.arbitrary Ω from
      funext fun s => hf _ _ fun k hk => absurd hk (Nat.not_lt_zero k)]
    exact h
  | succ S ih =>
    rw [show S+1+e = S+e+1 by omega,draws,draws]
    refine sum_congr rfl fun ω _ => ?_
    rw [ih]
    intro s s' h
    refine hf _ _ fun k hk => ?_
    cases k with
    | zero => rfl
    | succ k => exact h k (by omega)

namespace Reading
variable {T m : ℕ} {limit : Asked T m → Prop}

theorem online_head (hm : 0 < m) {S J : ℕ} {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) (hj : 0 < J)
    (hJ : J ≤ m) (hS : 0 < S) (hST : S ≤ T)
    (hl : limit fun j => if j.val < S then univ.filter fun r => r.val < J else ∅) :
    Covered T m limit (2*√((m:ℝ)*(V 0 + η)) + m/((S:ℝ)*η)) (ranksIn m 0 J) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : Nonempty (Ballot m) := ⟨1⟩
  have hT : 0 < T := hS.trans_le hST
  have hv : 0 < sampleValue η 1 J := by
    cases J with
    | zero => omega
    | succ n => exact sample_positive (by decide) n
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hS' : 0 < (S:ℝ) := Nat.cast_pos.mpr hS
  let w := sampleScale m J η
  have hw : 0 < w := sqrt_pos.mpr (mul_pos hm' hv)
  have hb : 0 ≤ headPadding η w J S := by unfold headPadding; positivity
  have hP : headPrice m J S η w = 2*w + m/((S:ℝ)*η) := by
    have hv' : (m:ℝ) * (sampleValue η 1 J / w) = w := by
      rw [← mul_div_assoc,div_eq_iff hw.ne',← sq]
      exact (sq_sqrt (mul_pos hm' hv).le).symm
    rw [headPrice,headPadding,mul_add,hv']
    ring
  obtain ⟨t,hleg,hfix,hrun⟩ := fixed_tree (T:=T) (m:=m) (limit:=limit) _ hl
    (fun x => headLottery J S η w (stream x)) (fun x => headLottery_normalized hw hS hb _)
    (fun x y h => headLottery_reads _ _ _ _ fun k hk i hi => by
      have hkT : k < T := hk.trans_le hST
      simp only [stream,hkT,dif_pos]
      exact h ⟨k,hkT⟩ i (by simp [hk,hi]))
  refine ⟨Unit,inferInstance,fun _ => headPrice m J S η w,fun _ => ⟨Unit,inferInstance,fun _ => 1,
    fun _ => zero_le_one,by simp,fun _ => t,fun _ => hleg⟩,fun _ _ => hfix,fun _ => ?_,?_,fun n hn P u hu a => ?_⟩
  · rw [hP]; positivity
  · have hv : w ≤ √((m:ℝ)*(V 0 + η)) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sampling_limit_bound hη.le hj) hm'.le)
    simp only [Fintype.sum_unique,hP]
    linarith
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hpart : part P u (ranksIn m 0 J) a = headMean J P (fun _ : Fin n => (1:ℝ)/n) u a := by
    unfold part headMean
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    simp only [ranksIn,mem_filter,mem_univ,true_and,Nat.zero_le]
    ring
  have h := head_welfare (b:=P) (p:=fun _ : Fin n => (1:ℝ)/n) hw hη h1 hJ hS hb
    (fun _ => by positivity) (uniform_total hn) hu a
  simp only [Fintype.sum_unique,hpart]
  refine h.trans (le_of_eq ?_)
  congr 1
  let p : Fin n → ℝ := fun _ => (1:ℝ)/n
  have he := draws_extra (p:=p) (uniform_total hn) (T-S) S
    (fun ds => ∑ i, headLottery J S η w (P ∘ ds) i * avg p u i) fun s s' h =>
      sum_congr rfl fun i _ => congrArg (· * avg p u i) (congrFun
        (headLottery_reads _ _ _ _ fun k hk i _ => by simp [h k hk]) i)
  rw [Nat.add_sub_of_le hST] at he
  refine he.symm.trans ?_
  rw [draws_sampled]
  unfold earned Rule.output
  simp only [Fintype.sum_unique,one_mul,hrun]
  refine congrArg _ (funext fun x => sum_congr rfl fun c _ => ?_)
  rw [← welfare_eq]
  refine congrArg (· * welfare u c) (congrFun ?_ c)
  refine headLottery_reads _ _ _ _ fun k hk i _ => ?_
  simp [stream,hk.trans_le hST]

#print axioms JointRanks.Reading.online_head
end Reading
end JointRanks
