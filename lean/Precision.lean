import Exact

/-! The Boolean below is exactly the computational premise of certified.
The evaluation does not prove a closed arithmetic identity in the kernel. -/
namespace JointRanks

def narrow (n : ℕ) (w : ℚ) : Bool :=
  decide (exactBack (1/(2*(n:ℚ))) 1 n - exactBack 0 1 n < w)

theorem certified (n : ℕ) (hn : 0 < n) (w : ℚ) (h : narrow n w = true) :
    let a := exactBack 0 1 n
    (a : ℝ) ≤ V 0 ∧ V 0 < (a : ℝ) + w := by
  have hx : exactBack (1/(2*(n:ℚ))) 1 n - exactBack 0 1 n < w := of_decide_eq_true h
  have ht := sub_lt_iff_lt_add'.mp hx
  have hr : (exactBack (1/(2*(n:ℚ))) 1 n : ℝ) < (exactBack 0 1 n : ℝ) + w := by
    exact_mod_cast ht
  exact ⟨(rational_bracket n hn).1,lt_of_le_of_lt (rational_bracket n hn).2 hr⟩

#print axioms certified

def display : IO Unit := do
  let width : ℚ := 1 / 10^57
  if !(narrow 1200 width) then throw (IO.userError "wide interval")
  if narrow 20 width then throw (IO.userError "short truncation accepted")
  if narrow 1200 0 then throw (IO.userError "zero width accepted")
  IO.println "narrow 1200 (1/10^57) = true"
  IO.println "narrow 20 (1/10^57) = false"
  IO.println "narrow 1200 0 = false"
  for k in [1,2,3,4,5,6,8] do
    let r : ℕ := k*k/4
    let L : ℚ := 2 / ((k:ℚ)^2)
    if !(decide (1 ≤ 2*(1+(r:ℚ))*L)) then throw (IO.userError "bad cutoff")
    let q := exactBack L 1 r
    IO.println s!"table {k} {r} {q.num} {q.den}"

#eval display
end JointRanks
