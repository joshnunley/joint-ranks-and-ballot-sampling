import TreeStale
import RareMany

/-! The leading term of the lower bound for a family of reading limits. -/
noncomputable section
namespace JointRanks.Rare
open Finset Filter Topology Real JointRanks.Reading
variable {ι : Type} {l : Filter ι} {m T h L N u : ι → ℕ}

theorem seen_card {L h' : ℕ} (hh : h' ≤ L) {T : ℕ} {S : History T L} (hc : ∀ j, Consistent (S j)) (j : Fin T) :
    (seen h' S j).card ≤ h' := by
  have hcut : Consistent (cut h' (S j)) := (hc j).subset (filter_subset _ _)
  unfold seen
  rw [hcut.names_card]
  calc (cut h' (S j)).card = ((cut h' (S j)).image Prod.fst).card :=
        (card_image_of_injOn hcut.1).symm
    _ ≤ (top L h').card := card_le_card fun i hi => by
        obtain ⟨e,he,rfl⟩ := mem_image.mp hi
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
    _ = h' := top_card hh

theorem seen_read {L o T h : ℕ} {hh : h ≤ L} {S : History T L} {R : Asked T (L+o)}
    (hS : Within hh S R) (hc : ∀ j, Consistent (S j)) (j : Fin T) :
    (seen h S j).card ≤ (R j).card := by
  refine le_trans ?_ (within_card hS j (hc j))
  exact card_image_le.trans (card_filter_le _ _)

theorem tree_asymptotic (lim : ∀ i, ∀ m, Asked (T i) m → Prop)
    (hc : ∀ i m, Closed (lim i m)) (hl : ∀ i m, lim i m fun _ => ∅)
    (hN : ∀ i m R, lim i m R → ∑ j, (R j).card ≤ N i)
    (hu : ∀ i, u i = h i ∨ ∀ m R, lim i m R → ∀ j, (R j).card ≤ u i)
    (hm : Tendsto m l atTop) (hh : Tendsto h l atTop)
    (hL1 : ∀ᶠ i in l, 0 < L i) (hLm : ∀ᶠ i in l, L i ≤ m i)
    (hL : Tendsto (fun i => (L i:ℝ)/m i) l (𝓝 0))
    (hKL : Tendsto (fun i => (groupSize (m i) (h i):ℝ)/L i) l (𝓝 0))
    (hcr : Tendsto (fun i => H (h i)*h i*m i/(groupSize (m i) (h i)*L i)) l (𝓝 0))
    (hNK : Tendsto (fun i => (N i:ℝ)/groupSize (m i) (h i)) l (𝓝 0))
    (hθ : Tendsto (fun i => (u i:ℝ)*N i/groupSize (m i) (h i)) l (𝓝 0))
    (hNh : Tendsto (fun i => (N i:ℝ)*h i/L i) l (𝓝 0))
    {b : ι → ℝ} (hb0 : ∀ᶠ i in l, 0 ≤ b i)
    (hb : Tendsto (fun i => (groupSize (m i) (h i):ℝ)*b i) l (𝓝 0))
    (hsp : ∀ᶠ i in l, ∀ (o : ℕ) (hs : Sizes (L i) (groupSize (m i) (h i)) (h i)
      (marking ((u i:ℝ)*N i/groupSize (m i) (h i)) (h i) (groupSize (m i) (h i)))),
      ∀ t : Tree (T i) (L i+o), t.legal (lim i (L i+o)) (fun _ => ∅) → ∀ A : Finset (Fin (L i)),
      A.card = groupSize (m i) (h i) → ∀ a ∈ A,
      fold hs.le (fun S _ => spoiled (marking ((u i:ℝ)*N i/groupSize (m i) (h i)) (h i)
        (groupSize (m i) (h i))) (h i) A a S) t (fun _ => ∅) ≤ b i)
    {c : ℝ} (hc1 : c < 1) :
    ∀ᶠ i in l, c*√((m i:ℝ)*H (h i)) ≤ distortion (T i) (m i) (lim i (m i)) := by
  set K : ι → ℕ := fun i => groupSize (m i) (h i)
  have hh0 := hh.eventually (eventually_gt_atTop 0)
  have hNL : Tendsto (fun i => (N i:ℝ)/L i) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hNh
    filter_upwards [hh0] with i hi
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by exact_mod_cast hi)
  have hx : Tendsto (fun i => (N i:ℝ)*(h i/((L i:ℝ)-N i))) l (𝓝 0) := by
    have h1 := hNh.div (hNL.const_sub 1) (by norm_num)
    rw [zero_div] at h1
    refine h1.congr' ?_
    filter_upwards [hL1,hNL.eventually (gt_mem_nhds zero_lt_one)] with i hL h2
    have e1 : (0:ℝ) < L i := Nat.cast_pos.mpr hL
    rw [div_lt_one e1] at h2
    have e2 : (L i:ℝ)-N i ≠ 0 := by linarith
    simp only [Pi.div_apply]
    rw [one_sub_div e1.ne']
    field_simp
  let θ (i : ι) : ℝ := (u i:ℝ)*N i/K i
  let κ (i : ι) : ℝ := (1-(N i:ℝ)/K i)⁻¹*(1-(N i:ℝ)*(h i/((L i:ℝ)-N i)))⁻¹
  have hκ : Tendsto κ l (𝓝 1) := by
    have h1 := ((hNK.const_sub 1).inv₀ (by norm_num)).mul ((hx.const_sub 1).inv₀ (by norm_num))
    simpa using h1
  have hKpos : ∀ᶠ i in l, 0 < K i := by
    filter_upwards [hh0,hm.eventually (eventually_gt_atTop 0)] with i hh hm
    exact Nat.cast_pos.mp ((sqrt_pos.mpr (Nat.cast_pos.mpr hm)).trans_le
      (group_root (m:=m i) hh))
  have hhK : Tendsto (fun i => (h i:ℝ)/K i) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hcr
    filter_upwards [hh0,hL1,hLm,hKpos] with i hh hL hLm hK
    have e1 : (1:ℝ) ≤ H (h i) := one_le_H hh
    have e2 : (L i:ℝ) ≤ m i := by exact_mod_cast hLm
    have e3 : (0:ℝ) < K i := Nat.cast_pos.mpr hK
    have e4 : (0:ℝ) < L i := Nat.cast_pos.mpr hL
    rw [div_le_div_iff₀ e3 (by positivity)]
    have : (h i:ℝ)*(K i*L i) ≤ (H (h i)*h i)*(K i*m i) := by
      gcongr
      exact le_mul_of_one_le_left (Nat.cast_nonneg _) e1
    calc _ ≤ _ := this
      _ = _ := by ring
  refine rare_asymptotic (T:=T) (h:=h) (L:=L) (θ:=θ) (κ:=κ) (ε:=fun i => K i*b i) lim
    (Eventually.of_forall fun i => hl i _) hm hh hL1 hLm
    (Eventually.of_forall fun i => ⟨(u i:ℚ)*N i/K i,by unfold θ; push_cast; rfl⟩)
    (Eventually.of_forall fun i => by unfold θ; positivity) hθ hκ
    (hb0.mono fun i h => mul_nonneg (Nat.cast_nonneg _) h) hb hL hKL hcr ?_ hc1
  filter_upwards [hh0,hKpos,hL1,hhK.eventually (gt_mem_nhds zero_lt_one),
    hKL.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hNK.eventually (gt_mem_nhds zero_lt_one),hNL.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hx.eventually (gt_mem_nhds zero_lt_one),hθ.eventually (gt_mem_nhds zero_lt_one),hb0,hsp]
    with i hh hK hL h1 h2 h3 h4 h5 h6 hb0 hsp o hhL ho r
  have eK : (0:ℝ) < K i := Nat.cast_pos.mpr hK
  have eL : (0:ℝ) < L i := Nat.cast_pos.mpr hL
  rw [div_lt_one eK] at h1 h3
  rw [div_lt_iff₀ eL] at h2 h4
  have hz := marking_sizes (L:=L i) (θ:=θ i) hh (by exact_mod_cast h1 : h i < K i)
    (by
      have h2 : (K i:ℝ) < 1/2*L i := h2
      have : (h i:ℝ)+K i ≤ L i := by linarith
      exact_mod_cast this) (by unfold θ; positivity) h6
  have hbal := marking_balance (θ:=θ i) hh (by exact_mod_cast h1 : h i < K i)
    (by unfold θ; positivity) h6
  exact tree_hyp hz (N:=N i) (u:=u i) (by exact_mod_cast h3)
    (by
      have h2 : (K i:ℝ) < 1/2*L i := h2
      have : (h i:ℝ)+N i < L i := by linarith
      exact_mod_cast this) h5 hbal (hc i _) (hN i _)
    (fun R S hS hR hcon j => by
      rcases hu i with e | e
      · rw [e]; exact seen_card hz.le hcon j
      · exact (seen_read hS hcon j).trans (e _ R hR j)) hb0 (hsp o hz) r

#print axioms JointRanks.Rare.tree_asymptotic
end JointRanks.Rare
