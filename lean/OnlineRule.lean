import FixedReads

/-! The online rule from the finite sample theorem as a rule in the sampling
model. It reads the first J positions of every draw, all requested in advance. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {T m : ℕ} {limit : Asked T m → Prop}

section stream
variable {Ω : Type} [Fintype Ω] [Nonempty Ω]

def stream (x : Fin T → Ω) (i : ℕ) : Ω := if h : i < T then x ⟨i,h⟩ else Classical.arbitrary Ω

omit [Fintype Ω] in
theorem stream_cons {t : ℕ} (ω : Ω) (x : Fin t → Ω) :
    stream (T:=t+1) (Fin.cons ω x) = fun i => Nat.casesOn i ω (stream x) := by
  funext i
  cases i with
  | zero => simp [stream]
  | succ i =>
    unfold stream
    by_cases h : i < t
    · have : (⟨i+1,Nat.succ_lt_succ h⟩ : Fin (t+1)) = Fin.succ ⟨i,h⟩ := rfl
      simp only [Nat.succ_lt_succ h,h,dif_pos,this,Fin.cons_succ]
    · have : ¬ i+1 < t+1 := fun h' => h (Nat.lt_of_succ_lt_succ h')
      simp only [this,h,dif_neg,not_false_iff]

theorem draws_sampled (p : Ω → ℝ) (t : ℕ) (f : (ℕ → Ω) → ℝ) :
    draws p t f = sampled (T:=t) p fun x => f (stream x) := by
  induction t generalizing f with
  | zero =>
    have : (stream (Ω:=Ω) (T:=0) default) = fun _ => Classical.arbitrary Ω := by
      funext i; simp [stream]
    simp only [draws,sampled,Fintype.sum_unique,univ_eq_empty,prod_empty,one_mul,this]
  | succ t ih =>
    rw [draws]
    unfold sampled
    rw [← (Fin.consEquiv fun _ : Fin (t+1) => Ω).sum_comp,Fintype.sum_prod_type]
    refine sum_congr rfl fun ω _ => ?_
    rw [ih]
    unfold sampled
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Fin.consEquiv,Equiv.coe_fn_mk]
    rw [Fin.prod_univ_succ,stream_cons]
    simp only [Fin.cons_zero,Fin.cons_succ]
    ring

end stream

theorem online_upper (hm : 0 < m) {J : ℕ} {η : ℝ} (hη : 0 < η) (h1 : η ≤ 1) (hj : 0 < J)
    (hJ : J ≤ m) (ht : 0 < T) (hl : limit fun _ => univ.filter fun r => r.val < J) :
    preset T m limit ≤ 2*√((m:ℝ)*(V 0 + η)) + m/((T:ℝ)*η) + m * missed m J := by
  have : NeZero m := ⟨hm.ne'⟩
  have hx : 0 ≤ missed m J := by unfold missed; split <;> positivity
  refine early_le (by positivity) fun n hn => ?_
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have : Nonempty (Ballot m) := ⟨1⟩
  let l := sampleScale m J η
  obtain ⟨t,hleg,hfix,hrun⟩ := fixed_tree (T:=T) (m:=m) (limit:=limit)
    (fun _ => univ.filter fun r => r.val < J) hl
    (fun x => sampleLottery J T η l (stream x))
    (fun x => (finite_sample (b:=fun _ : Unit => (1 : Ballot m)) (p:=fun _ => 1) hη h1 hj hJ ht
      (fun _ => zero_le_one) (by simp)).1 _)
    (fun x y h => (finite_sample (b:=fun _ : Unit => (1 : Ballot m)) (p:=fun _ => 1) hη h1 hj hJ ht
      (fun _ => zero_le_one) (by simp)).2.1 _ _ fun k hk i hi => by
        simp only [stream,hk,dif_pos]
        exact h ⟨k,hk⟩ i (by simpa using hi))
  refine ⟨⟨Unit,inferInstance,fun _ => 1,fun _ => zero_le_one,by simp,fun _ => t,
    fun _ => hleg⟩,fun _ => hfix,fun P u hu a => ?_⟩
  have h := (finite_sample (b:=P) (p:=fun _ : Fin n => (1:ℝ)/n) hη h1 hj hJ ht
    (fun _ => by positivity) (uniform_total hn)).2.2 u hu a
  rw [← welfare_eq,draws_sampled] at h
  unfold earned Rule.output
  simp only [Fintype.sum_unique,one_mul,hrun]
  have hE : 0 ≤ sampled (T:=T) (fun _ : Fin n => (1:ℝ)/n) (fun x =>
      ∑ c, sampleLottery J T η l (stream (P ∘ x)) c * welfare u c) := by
    refine sampled_nonneg (fun _ => by positivity) fun x => sum_nonneg fun c _ => ?_
    rw [← hrun]
    exact mul_nonneg ((t.run_lottery _ hleg _).1 c) (welfare_nonneg hu c)
  have hv : l ≤ √((m:ℝ)*(V 0 + η)) :=
    sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sampling_limit_bound hη.le hj) (Nat.cast_nonneg m))
  have he (x : Fin T → Fin n) : ∑ c, sampleLottery J T η l (P ∘ stream x) c *
        avg (fun _ => (1:ℝ)/n) u c =
      ∑ c, sampleLottery J T η l (stream (P ∘ x)) c * welfare u c := by
    refine sum_congr rfl fun c _ => ?_
    rw [← welfare_eq]
    refine congrArg (· * welfare u c) (congrFun ?_ c)
    refine (finite_sample (b:=fun _ : Unit => (1 : Ballot m)) (p:=fun _ => 1) hη h1 hj hJ ht
      (fun _ => zero_le_one) (by simp)).2.1 _ _ fun k hk i _ => ?_
    simp [stream,hk]
  change welfare u a ≤ (2*l + m/((T:ℝ)*η) + m * missed m J) * sampled _ (fun x =>
    ∑ c, sampleLottery J T η l (P ∘ stream x) c * avg (fun _ => (1:ℝ)/n) u c) at h
  simp only [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hE)

#print axioms JointRanks.Reading.draws_sampled
#print axioms JointRanks.Reading.online_upper
end JointRanks.Reading
