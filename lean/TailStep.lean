import Potential

/-! The two bounds for the actual wave polynomial give one local
charge inequality, valid through a change of degree. -/
noncomputable section
namespace JointRanks
open Real
variable {S c j R D : ℝ} {n : ℕ}

def account (R D S : ℝ) :=
  32/R * (reserve R 0 - reserve R S) + spent S/R + (late S + 1)/D^2

theorem kernel_payment (hn : 0 < n) (hj : 0 < j) (hs : 0 ≤ S) (hs' : S ≤ j)
    (hd : 3*j ≤ 16*(n:ℝ)^2) :
    kernel n (S/j) * (1+S) ≤ 8 := by
  obtain ⟨hk,ht,hp,_⟩ := kernel_bounds hn (div_nonneg hs hj.le)
    ((div_le_iff₀ hj).mpr (by simpa using hs'))
  rw [← mul_div_assoc] at hp
  have he := (div_le_iff₀ hj).mp hp
  have hu := mul_le_mul_of_nonneg_left hd (mul_nonneg hk hs)
  have h : kernel n (S/j) * S ≤ 16/3 := by
    apply le_of_mul_le_mul_right _ hj
    linarith only [hu,he]
  linarith only [h,ht]

theorem payment_step (hr : 1 ≤ R) (hs : 0 ≤ S) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hj : R+S ≤ j) (hn : 0 < n) (hd : (n:ℝ) = D ∨ 3*j ≤ 16*(n:ℝ)^2) :
    c/j * kernel n (S/j) ≤ account R D (S+c) - account R D S := by
  have hr' : 0 < R := by linarith
  have hj' : 0 < j := by linarith
  have hs' : S ≤ j := by linarith
  have h1 := reserve_step hr hs hc hc' hj
  have h0 : 0 ≤ 8*c/(j*(1+S)) := by positivity
  have h2 := div_nonneg (sub_nonneg.mpr (late_mono (le_add_of_nonneg_right hc : S ≤ S+c)))
    (sq_nonneg D)
  have h3 := div_nonneg (sub_nonneg.mpr (min_le_min (le_add_of_nonneg_right hc : S ≤ S+c)
    (le_refl (2:ℝ)))) hr'.le
  change 0 ≤ (spent (S+c) - spent S)/R at h3
  unfold account
  rcases hd with hd|hd
  · obtain ⟨_,ht,hp,_⟩ := kernel_bounds hn (div_nonneg hs hj'.le)
      ((div_le_iff₀ hj').mpr (by simpa using hs'))
    rcases le_total S 1 with h|h
    · have hl : c/j * kernel n (S/j) ≤ (spent (S+c)-spent S)/R := by
        rw [spent_step h hc']
        exact (mul_le_of_le_one_right (by positivity) ht).trans
          (div_le_div_of_nonneg_left hc hr' (by linarith))
      simp only [sub_div,add_div] at h2 hl ⊢
      linarith only [h1,h0,h2,hl]
    · have hs0 : 0 < S := by linarith
      have hD : 0 < D := hd ▸ (by exact_mod_cast hn : 0 < (n:ℝ))
      rw [hd] at hp
      have hl : c/j * kernel n (S/j) ≤ (late (S+c)-late S)/D^2 := by
        apply le_trans _ (div_le_div_of_nonneg_right (late_step h hc hc') (sq_nonneg D))
        have he := mul_le_mul_of_nonneg_left hp hc
        field_simp at he ⊢
        linarith only [he]
      simp only [sub_div,add_div] at hl h3 ⊢
      linarith only [h1,h0,h3,hl]
  · have hl : c/j * kernel n (S/j) ≤ 8*c/(j*(1+S)) := by
      have he := mul_le_mul_of_nonneg_left (kernel_payment hn hj' hs hs' hd) hc
      field_simp
      linarith only [he]
    simp only [sub_div,add_div] at h2 h3 ⊢
    linarith only [h1,hl,h2,h3]

#print axioms kernel_payment
#print axioms payment_step
end JointRanks
