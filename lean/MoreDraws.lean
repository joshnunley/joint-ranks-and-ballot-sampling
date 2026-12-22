import LargeLimits

/-! A rule may ignore some of its draws, so more draws and more reads help. -/
noncomputable section
namespace JointRanks.Reading
open Finset Real
variable {T T' m : ℕ}

/-- The same record of requests with further draws that were never read. -/
def extend (T' : ℕ) (S : Asked T m) (j : Fin T') : Finset (Fin m) :=
  if h : j.val < T then S ⟨j,h⟩ else ∅

def Tree.widen (h : T ≤ T') : Tree T m → Tree T' m
  | .stop q => .stop q
  | .ask j r t => .ask (Fin.castLE h j) r fun c => (t c).widen h

theorem Tree.widen_run (h : T ≤ T') (t : Tree T m) (x : Fin T' → Ballot m) :
    (t.widen h).run x = t.run fun j => x (Fin.castLE h j) := by
  induction t with
  | stop q => rfl
  | ask j r t ih => exact ih _

theorem Tree.widen_legal (h : T ≤ T') {limit : Asked T m → Prop} {limit' : Asked T' m → Prop}
    (hl : ∀ S, limit S → limit' (extend T' S)) (t : Tree T m) (S : Asked T m)
    (ht : t.legal limit S) : (t.widen h).legal limit' (extend T' S) := by
  induction t generalizing S with
  | stop q => exact ⟨hl _ ht.1,ht.2⟩
  | ask j r t ih =>
    intro c
    have h1 : Function.update (extend T' S) (Fin.castLE h j)
        (insert r (extend T' S (Fin.castLE h j))) =
        extend T' (Function.update S j (insert r (S j))) := by
      have h2 : extend T' S (Fin.castLE h j) = S j := by simp [extend]
      funext i
      by_cases hi : i = Fin.castLE h j
      · subst hi
        rw [Function.update_self,h2]
        simp [extend]
      · rw [Function.update_of_ne hi]
        unfold extend
        split
        · rename_i h3
          have h4 : (⟨i.val,h3⟩ : Fin T) ≠ j := fun e => hi (by rw [← e]; rfl)
          rw [Function.update_of_ne h4]
        · rfl
    rw [h1]
    exact ih c _ (ht c)

theorem sampled_widen {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : Ω → ℝ} (hs : ∑ ω, p ω = 1)
    (h : T ≤ T') (f : (Fin T → Ω) → ℝ) :
    sampled (T:=T') p (fun x => f fun j => x (Fin.castLE h j)) = sampled p f := by
  have key := draws_extra hs (T'-T) T (fun s => f fun j => s j.val) fun s s' e =>
    congrArg f (funext fun j => e _ j.isLt)
  rw [Nat.add_sub_of_le h,draws_sampled,draws_sampled] at key
  have h1 (x : Fin T' → Ω) : (fun j : Fin T => stream x j.val) = fun j => x (Fin.castLE h j) := by
    funext j
    simp only [stream,j.isLt.trans_le h,dif_pos]
    rfl
  have h2 (x : Fin T → Ω) : (fun j : Fin T => stream x j.val) = x := by
    funext j
    simp [stream]
  simpa only [h1,h2] using key

theorem Tree.widen_fixed (h : T ≤ T') (t : Tree T m) {l : List (Fin T × Fin m)} (ht : t.fixed l) :
    (t.widen h).fixed (l.map fun e => (Fin.castLE h e.1,e.2)) := by
  induction t generalizing l with
  | stop q => obtain rfl := ht; rfl
  | ask j r t ih =>
    obtain ⟨l',rfl,ht⟩ := ht
    exact ⟨_,rfl,fun c => ih c (ht c)⟩

/-- The rule with further draws attains the same factors. -/
theorem widen_rule (h : T ≤ T') {limit : Asked T m → Prop} {limit' : Asked T' m → Prop}
    (hl : ∀ S, limit S → limit' (extend T' S)) (r : Rule T m limit) :
    ∃ r' : Rule T' m limit', (r.Early → r'.Early) ∧
      ∀ (n : ℕ) (G : ℝ), 0 < n → guarantees n r G → guarantees n r' G := by
  have he : extend T' (fun _ : Fin T => (∅ : Finset (Fin m))) = fun _ => ∅ := by
    funext j; simp [extend]
  let r' : Rule T' m limit' := ⟨r.Seed,r.finite,r.weight,r.nonneg,r.total,
    fun s => (r.tree s).widen h,fun s => by
      rw [← he]; exact (r.tree s).widen_legal h hl _ (r.legal s)⟩
  refine ⟨r',fun hr s => (hr s).imp' _ fun _ ht => (r.tree s).widen_fixed h ht,
    fun n G hn hr P u hu a => (hr P u hu a).trans_eq ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  congr 1
  unfold earned
  rw [← sampled_widen (uniform_total hn) h]
  refine congrArg _ (funext fun x => sum_congr rfl fun c _ => ?_)
  congr 1
  change ∑ s, r.weight s * (r.tree s).run _ c = ∑ s, r.weight s * ((r.tree s).widen h).run _ c
  refine sum_congr rfl fun s _ => ?_
  rw [Tree.widen_run]
  rfl

theorem distortion_widen (hm : 0 < m) (h : T ≤ T') {limit : Asked T m → Prop}
    {limit' : Asked T' m → Prop} (h0 : limit fun _ => ∅)
    (hl : ∀ S, limit S → limit' (extend T' S)) :
    distortion T' m limit' ≤ distortion T m limit := by
  refine csInf_le_csInf (factors_below T' m limit') ⟨_,uniform_factor hm h0⟩ fun G hG =>
    ⟨hG.1,fun n hn => ?_⟩
  obtain ⟨r,hr⟩ := hG.2 n hn
  obtain ⟨r',_,h'⟩ := widen_rule h hl r
  exact ⟨r',h' n G hn hr⟩

theorem early_widen (hm : 0 < m) (h : T ≤ T') {limit : Asked T m → Prop}
    {limit' : Asked T' m → Prop} (h0 : limit fun _ => ∅)
    (hl : ∀ S, limit S → limit' (extend T' S)) : preset T' m limit' ≤ preset T m limit := by
  refine csInf_le_csInf (early_below T' m limit') ⟨_,uniform_early hm h0⟩ fun G hG =>
    ⟨hG.1,fun n hn => ?_⟩
  obtain ⟨r,he,hr⟩ := hG.2 n hn
  obtain ⟨r',he',h'⟩ := widen_rule h hl r
  exact ⟨r',he' he,h' n G hn hr⟩

theorem sampleCost_antitone (hm : 0 < m) (h : T ≤ T') : sampleCost m T' ≤ sampleCost m T :=
  distortion_widen hm h (by simp [perDraw]) fun S _ j =>
    (card_le_univ _).trans_eq (Fintype.card_fin m)

theorem altogether_extend (h : T ≤ T') (S : Asked T m) (hS : altogether T S) :
    altogether T' (extend T' S) := by
  unfold altogether at hS ⊢
  refine le_trans ?_ (hS.trans h)
  have h1 : (univ.map (Fin.castLEEmb h)) ⊆ (univ : Finset (Fin T')) := subset_univ _
  rw [← sum_subset h1 fun j _ hj => ?_,sum_map]
  · refine le_of_eq (sum_congr rfl fun j _ => ?_)
    simp [extend]
  · unfold extend
    rw [dif_neg,card_empty]
    intro h2
    exact hj (mem_map.mpr ⟨⟨j,h2⟩,mem_univ _,rfl⟩)

theorem readCost_antitone (hm : 0 < m) (h : T ≤ T') : readCost m T' ≤ readCost m T :=
  distortion_widen hm h (by simp [altogether]) (altogether_extend h)

theorem earlyRead_antitone (hm : 0 < m) (h : T ≤ T') : earlyRead m T' ≤ earlyRead m T :=
  early_widen hm h (by simp [altogether]) (altogether_extend h)

/-- A limit on all reads is a special case of complete draws. -/
theorem sample_read (hm : 0 < m) : sampleCost m T ≤ readCost m T :=
  distortion_mono hm (by simp [altogether]) fun _ _ _ =>
    (card_le_univ _).trans_eq (Fintype.card_fin m)

theorem distortion_one (hm : 0 < m) {limit : Asked T m → Prop} (h0 : limit fun _ => ∅) :
    1 ≤ distortion T m limit := by
  refine le_distortion hm h0 one_pos fun r G _ hr => ?_
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  let u : Fin 1 → Fin m → ℝ := fun _ _ => 1/m
  have hw (c) : welfare u c = 1/m := by simp [welfare,u]
  have h := hr (fun _ => 1) u (fun _ => ⟨fun _ => by positivity,by simp [u,hm'.ne'],
    fun _ _ _ => le_rfl⟩) ⟨0,hm⟩
  have he : earned r (fun _ : Fin 1 => (1 : Ballot m)) u = 1/m := by
    unfold earned
    simp only [hw,← sum_mul,(r.output_lottery _).2,one_mul]
    exact sampled_const (uniform_total one_pos) _
  rw [he,hw] at h
  have := mul_le_mul_of_nonneg_right h hm'.le
  rwa [mul_assoc,one_div_mul_cancel hm'.ne',mul_one] at this

theorem distortion_field (hm : 0 < m) {limit : Asked T m → Prop} (h0 : limit fun _ => ∅) :
    distortion T m limit ≤ m := csInf_le (factors_below T m limit) (uniform_factor hm h0)

#print axioms JointRanks.Reading.distortion_widen
#print axioms JointRanks.Reading.distortion_one
end JointRanks.Reading
