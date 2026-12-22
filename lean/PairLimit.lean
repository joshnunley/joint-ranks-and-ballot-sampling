import SizeTheorem

/-! Theorem 1 when every head-to-head total is also supplied. For d ≥ 2 the tables already
give these totals. For d = 1 the bound comes from the elections of prescribed size. -/
noncomputable section
namespace JointRanks.Reading
open Finset Equiv Filter Topology Real JointRanks.Rare JointRanks.Degree
variable {m d n : ℕ}

theorem pair_sum (G : Ballot m) (a c : Fin m) : (if G.symm a < G.symm c then (1:ℤ) else 0) =
    ∑ i, ∑ j, if i < j then (if matches_ {(i,a),(j,c)} G then 1 else 0) else 0 := by
  have h (i j) : matches_ {(i,a),(j,c)} G ↔ i = G.symm a ∧ j = G.symm c := by
    unfold matches_
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,Equiv.eq_symm_apply]
  simp only [h]
  rw [sum_eq_single (G.symm a),sum_eq_single (G.symm c)]
  · simp
  · intro j _ hj; simp [hj]
  · simp
  · intro i _ hi; simp [hi]
  · simp

/-- Tables of order two or more give all head-to-head totals. -/
theorem tables_pairs (h2 : 2 ≤ d) (hd : d ≤ m) {P Q : Fin n → Ballot m}
    (h : Agree (tableStats m d) P Q) : Agree (tableStats m d ∪ pairStats m) P Q := by
  classical
  rintro κ (hκ | ⟨a,c,rfl⟩)
  · exact h κ hκ
  · have key (P : Fin n → Ballot m) : ∑ v, (if (P v).symm a < (P v).symm c then (1:ℤ) else 0) =
        ∑ i, ∑ j, if i < j then ((univ.filter fun v => matches_ {(i,a),(j,c)} (P v)).card:ℤ) else 0 := by
      simp only [pair_sum]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      split
      · rw [sum_boole]
      · simp
    dsimp only
    rw [key,key]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have h3 : (places ({(i,a),(j,c)} : Entries (Fin m))).card ≤ d :=
      card_image_le.trans (card_le_two.trans h2)
    rw [seen_same hd h h3]

theorem pair_le (hm : 0 < m) : pairCost m d ≤ tableCost m d :=
  data_mono hm fun _ _ h κ hκ => h κ (Or.inl hκ)

theorem pair_eq (hm : 0 < m) (h2 : 2 ≤ d) (hd : d ≤ m) : pairCost m d = tableCost m d :=
  le_antisymm (pair_le hm) (data_mono hm fun _ _ h => tables_pairs h2 hd h)

/-- Theorem 1 with head-to-head totals, lower bound. -/
theorem pair_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) : ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ m →
    (1-ε)*tableLead m d ≤ pairCost m d := by
  obtain ⟨C,hC⟩ := JointRanks.Size.size_sharp hε hε1
  have hL : ∀ᶠ m : ℕ in atTop, 4 ≤ log (m:ℝ) :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [hC,hL,JointRanks.Hide.table_lower hε hε1,eventually_gt_atTop 0] with m h1 h2 h3 hm d h0 hd
  rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | h4
  · obtain ⟨n,hn⟩ := exists_nat_ge (max (C*JointRanks.Size.scale m) 1)
    have hn0 : 0 < n := by
      have : (1:ℝ) ≤ n := (le_max_right _ _).trans hn
      exact_mod_cast this
    rw [JointRanks.Size.lead_one h2]
    exact (h1 n ((le_max_left _ _).trans hn)).trans (sized_le hm hn0)
  · rw [pair_eq hm h4 hd]
    exact h3 d h0

variable {ι : Type} {l : Filter ι} {m d : ι → ℕ}

/-- Theorem 1 when every head-to-head total is also supplied. -/
theorem pair_limit (hm : Tendsto m l atTop) (hd : ∀ᶠ i in l, 0 < d i) (hdm : ∀ᶠ i in l, d i ≤ m i) :
    Tendsto (fun i => pairCost (m i) (d i)/tableLead (m i) (d i)) l (𝓝 1) := by
  have hm0 := hm.eventually_gt_atTop 0
  refine ratio_one (hm0.mono fun i h => tableLead_pos h) (fun c hc => ?_) fun c hc => ?_
  · obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min (1-c) 1 from lt_min (by linarith) one_pos)
    filter_upwards [hm.eventually (pair_lower h1 (h2.trans_le (min_le_right _ _))),hd,hdm,hm0]
      with i a1 a2 a3 a4
    refine le_trans ?_ (a1 (d i) a2 a3)
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (1-c) 1]) (tableLead_pos a4).le
  · obtain ⟨ε,h1,h2⟩ := exists_between (show 0 < min (c-1) 1 from lt_min (by linarith) one_pos)
    filter_upwards [hm.eventually (table_upper h1 (h2.le.trans (min_le_right _ _))),hd,hdm,hm0]
      with i a1 a2 a3 a4
    refine (pair_le a4).trans ((a1 (d i) a2 a3).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith [min_le_left (c-1) 1]) (tableLead_pos a4).le

#print axioms JointRanks.Reading.tables_pairs
#print axioms JointRanks.Reading.pair_limit
end JointRanks.Reading
