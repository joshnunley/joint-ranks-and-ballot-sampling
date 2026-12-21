# Correspondence between the paper and Lean

All declarations below use the namespace `JointRanks`. The [build order](lean/modules.txt) is a full source inventory. The entry points for the two finite guarantees are [displayed_bound](lean/TablePrice.lean) together with [table_guarantee](lean/TableRule.lean), and [finite_sample](lean/SampleRule.lean). The paper numbers in this guide refer to the text dated 21 December 2026.

## The variational problem in Section 2

| Step | Lean result | Meaning |
|---|---|---|
| 1 | [step_upper and step_attained](lean/OneBallot.lean) | For available mass z, y is mass left and z−y is spent at rank j. Optimize the present return plus the quadratic continuation. The maximizing residual is positive if z is positive. |
| 2 | [optimal](lean/FiniteLists.lean) | The recursive score spends one list entry and advances one rank. Starting at z=1 gives the sum of each entry times its remaining mass divided by its rank, plus L times final residual squared. At the cutoff no nonnegative suffix can improve the empty suffix. The bounds and attainment include every feasible finite length. |
| 3 | [finite_value and zero_bracket](lean/Value.lean) | V is the supremum of these scores. Truncating at n is exact when 2(n+1)L ≥ 1. For L=0 the two finite recursions use terminal coefficients zero and 1/(2n). |
| 4 | [rational_value and rational_bracket](lean/Exact.lean) | Casting the rational computation into the reals gives those same real-value theorems. |
| 5 | [certified](lean/Precision.lean) | For n positive, the precise remaining computation is narrow n w = true. It implies that the true V(0) lies between the lower rational and that rational plus w. |

The Lean evaluator runs that Boolean at n=1200 with w=10⁻⁵⁷. The same predicate rejects n=20 and zero width. This large closed evaluation is external to the kernel proof. Read [interface.py](interface.py) to see the comparison with independent rational iteration and continuants in [transition.py](examples/transition.py). For the seven transition rows c=k/4, L=2/k² and n=floor(k²/4). Lean checks the cutoff and outputs the numerator and denominator. The Python reader checks every exact value, rejects a missing or duplicate row, a changed value and a changed depth, and recomputes both endpoints at each tested depth. The approximate final column has no proof role.

The proof does not identify V(0) with the manuscript's exponential integral. It does not prove the full minimax theorem, its asymptotics, matching elections or sampling tradeoffs. The interval concerns V(0) as defined by the optimization. No numerical example is an assumption in finite_value or zero_bracket.

## Rank information

[Observations.lean](lean/Observations.lean) starts with two weighted laws on a finite ballot space and equality of all name-to-rank tables for at most d names. A ballot is a bijection from ranks to names. Conditioning on specified occupants at any tuple of at most d positions either produces an empty event or reduces to one such table entry. This includes repeated positions. Summation proves equality of every real observable of that tuple.

[Charge.lean](lean/Charge.lean) proves equality of weighted expectations when a fixed tuple is multiplied by a power of an additive rank summary. Expansion consumes one position per factor, even when the added term depends on the original tuple. For charge_visible the tuple includes r initial positions and a distinguished rank. An indicator for a designated candidate can enter its coefficient. A polynomial of degree at most s−1 is observable if r+s ≤ d. [Marginal.lean](lean/Marginal.lean) derives this input from tables for exactly d names when d is at most the number of candidates. It extends a set of specified names to size d and partitions the original event by all rank assignments on the larger set.

## Observable charges

| Conclusion | Formal statement and manuscript connection |
|---|---|
| Polynomial expansion | [KernelPolynomial.lean](lean/KernelPolynomial.lean) constructs the unnormalized polynomial by a two-step recurrence. The identity `sine` equates its value times sin²(φ) with sin²(sφ). The value at zero is s² by `origin`. Division by s² gives exactly the normalized kernel in the manuscript for s positive. The degree is at most s−1. |
| Pointwise estimates | [KernelBounds.lean](lean/KernelBounds.lean) uses discrete second differences to prove the lower tangent and both upper estimates. The inverse upper estimate uses a product to include zero. The trigonometric and polynomial statements are checked without numerical approximation. |
| Expected charge at a position | [KernelCharge.lean](lean/KernelCharge.lean) defines the initial residual, clipped weight, charge factor and candidate indicator. For any initial tuple, distinguished position and intervening set, `rival_visible` derives equality from the exact order-d tables when s is positive and r+s ≤ d. In the manuscript take the tuple of the first r positions followed by j and the intervening positions strictly between r and j. |
| Pointwise domination | [Domination.lean](lean/Domination.lean) proves `shortfall` for the tail with nonnegative weights, positive j, at most j intervening positions and s²−1 ≤ 3j/4. The initial mass u is the sum of the weights of the first r names. The result includes a zero residual. The sum and degree choice appear below. |

## Reading ballots adaptively

[AdaptiveRead.lean](lean/AdaptiveRead.lean) fixes the random seed of a procedure and represents the requests by a finite decision tree. Each node can query any rank on any draw, including one visited earlier. A leaf returns a real payoff. Each branch may prescribe at most d distinct rank and answer pairs per draw. A repeated identical request adds no new pair. The history of each draw has a product probability because draws are independent. The proof handles incompatible answers by giving them zero mass. The theorem `interleaved` gives equality of expected payoff under two ballot laws with identical tables. Winner indicators recover output probabilities. Randomization can then be averaged in the written argument. The quantitative lower bounds for limited draws have additional likelihood estimates and are outside this theorem.

Run `python3 -B examples_check.py` from the repository root for the additional finite tests and examples. These are separate from the proof checks. The continued fraction implementation under examples supplies the independent evaluation in the interface. The script under checks with the same base name as an example has a different role. No example establishes an asymptotic theorem.

## Constructing the lottery

The next four files concern a single trial at positive mass l (λ in the paper). Let m be the number of candidates, e the omitted-rank allowance and T the number of rounds.

* [WeightUpdate](lean/WeightUpdate.lean) defines the weights with unit initial values. It bounds the log growth of each weight and of the total using each rounded gain in [0,2].
* [WeightRegret](lean/WeightRegret.lean) sums the growth inequalities for the same normalized weights. Each rival’s mean gain is at most the mean weighted gain plus 2/m + m log(m)/T.
* [Lottery](lean/Lottery.lean) proves that adding b to every coordinate of the mean measure and dividing by l+mb gives a lottery covering every rival for every unit-sum welfare vector satisfying the round inequalities.
* [Trial](lean/Trial.lean) combines these. Take b equal to the greatest mean rounded gain plus e. If the weighted rounded gain is at most C in every round and every rival shortfall is bounded by its rounded gain plus e, the output probabilities give welfare at least the optimum divided by l+mb, and b ≤ C + 2/m + m log(m)/T + e. In the paper T=m³. The actual recurrence below is defined for all natural times.

## From the costs on individual ballots to the trial

Begin with [finite_trial](lean/Aggregated.lean). Use a probability mass function p on a finite set of ballots. Let f(t,ω,i) be the unrounded charge for candidate i on ballot ω at round t, with time indexed from zero. This theorem averages f before rounding up to a multiple of 1/m. The [averaging identities](lean/Averaging.lean) transfer a weighted cost bound and a rival shortfall bound separately. The first incurs an extra 1/m, while the second benefits from rounding up.

Use R = r+1 for the first paid position after the initial list. In these files ρ denotes the residual after the initial positions, clipped at zero. Let

$$
  L = \frac{32\log(1+R)+2}{4R} + \frac{\log J+1}{4D^2}.
$$

* [Potential](lean/Potential.lean), [TailStep](lean/TailStep.lean) and [TailSum](lean/TailSum.lean) prove that the sum of the polynomial terms weighted by cᵢ/j is at most 4L. The three changes are the decrease in log(1+R/(1+S)), the increase in min(S,2) and the increase in log(max(S,1))−1/max(S,1). They cover all steps including the first crossing of S=1.
* [BallotCost](lean/BallotCost.lean) clips the initial entries, identifies the tail multiplier ρ²/4 including ρ=0, and bounds the sum by V(L). [DegreeChoice](lean/DegreeChoice.lean) uses the floor of the square root and the cutoff D from the paper. The degree is positive, is at most D, obeys the shortfall hypothesis and meets the cost condition.
* With those inputs, finite_trial proves the output is a lottery, establishes the welfare inequality and gives b ≤ V(L)/λ + 3/m + m log(m)/T + e. Here e is the omitted-rank allowance. The theorem permits every positive number T of rounds. Choosing T=m³ gives the extra terms 3 + log(m)/m + me in the distortion bound.

## From ranked ballots to the selected price in (12)

Here $m$ is positive. A ballot $B$ is a permutation from positions to candidates. Both are indexed by `Fin m` from zero. A profile is any finite type $\Omega$ of voters or atoms, with a ballot map $b$ and probability vector $p$. Hence two voters can have the same ranking and different utilities. Uniform weights give an ordinary fixed election. A rival $a$ occurs at internal index $k=(B^{-1}a).\mathrm{val}$, so the paper uses $j=k+1$.

1. [RankCharge](lean/RankCharge.lean) defines a charge on the sequence $z_i=y_{B(i)}$. It uses the shortfall expression through the first $r$ ranks, formula (9) for the next $n=J-r$, and zero after that. In the tail the sum of factors has precisely $k-r$ terms. At zero residual the factor uses Lean's total division and the prefactor is zero. `rank_bounds` puts all charges in $[0,1]$. `rank_dominates` covers the omitted positions by $e=1/J$ if $J<m$ and zero otherwise.
2. [RankCost](lean/RankCost.lean) proves `prefix_sum` by advancing the list. Clipping the residual at each step agrees with clipping the running residual as all masses are nonnegative. The function `pos` extends positions by reduction modulo $m$ to define a total sequence. All accessed indices in the theorem are below $m$. `bill` pulls the charge back to each name, and `bill_split` gives exactly the reindexing predicate in [Aggregated](lean/Aggregated.lean) by a permutation sum and two consecutive ranges. The prefix and tail lists are the restriction of that same sequence.
3. [RankWelfare](lean/RankWelfare.lean) defines `agrees` by nonnegativity, unit sum and weak decrease along the ranking. `ballot_shortfall` proves (7) using both initial sums of utilities and initial sums of measure times utility. The latter covers $Y_j u_a$, and the former gives $ju_a\le1$. `bill_welfare` composes the two pointwise inequalities.
4. [RankVisible](lean/RankVisible.lean) inserts the indicator for a particular rival at each position. `through` records the first $r$ names and the distinguished position. `between_sum` reindexes the distinct intervening ranks. `position_visible` uses a direct prefix observable, the tail result, or zero. Exactly one indicator survives for each candidate. `bill_visible` sums the equal expectations, including all positions.
5. [BallotTrial](lean/BallotTrial.lean) defines the actual update in `play`. Its initial weights are one. At every step the weights determine $y$, the ballot charges are averaged over $p$, each coordinate is rounded up to a multiple of $1/m$, then weights are multiplied by $1+g_i/m$. `play_eq` and `play_pos` identify these weights and their positive normalizer. `ballot_trial` now applies the earlier conditional theorem with the actual lists, pointwise bounds, sorted utilities and maximum padded gain.
6. [ChooseTrial](lean/ChooseTrial.lean) uses mass $i+1$ for $0\le i<m$. `least_trial` proves selection of the smallest mass attaining the minimum measured price. This rule needs no analytic value $V$. [TableRule](lean/TableRule.lean) supplies the actual floor, both ceilings, cutoff, degree budget and $T=m^3$. `table_guarantee` proves nonnegativity, mass one, price comparisons for every trial and simultaneous welfare control. [TablePrice](lean/TablePrice.lean) rewrites these comparisons as (12), including the minimum and the three additive errors. In Lean $L$ is `limitCost`, and $J=r+n$.
7. [Electorates](lean/Electorates.lean) proves `same_rule` for two different voter types, distributions and ballot maps. `commonData` states equality of the rank assignments for every set of exactly $d$ names. Embed the laws on the disjoint union, padding each by zeros. Equal expected charges at fixed weights imply equal gains by induction and therefore identical prices, tie choices and lotteries. No positivity is needed for that equality.

To apply this proof, supply $1\le d\le m$, a nonnegative mass function summing to one, and compatible utilities. Every rival's welfare is bounded by the returned price times the lottery's welfare. Since total welfare across candidates is one, some rival has positive welfare and the lottery has positive welfare too. Passing to the distortion ratio is then elementary. Invariance guarantees a function of the tables. The explicit expansion algorithm, rational bit complexity, lower constructions and asymptotic minimax claim in Theorem 1 have separate written arguments.

### One round, Section 3.4

For $abc, acb, cab$ with equal mass, $d=1$, $\lambda=1$, $m=3$, one has $r=0$, $J=3$ and $s_j=1$. With initial weights one, the charge is $2/(3j)$. The expected charges $5/9,7/27,11/27$ round up to $2/3,1/3,2/3$. The new weights are proportional to $11,10,11$. [ballots.py](tests/ballots.py) computes these first means by the polynomial recurrence and compares the ordered-tuple expansion in [rank_tensors.py](examples/rank_tensors.py). The implementation multiplies each weight by the same extra factor $m^2$ at each step. This leaves the next normalized vector unchanged. Its tally stores occupants of sets of positions, obtained from rank assignments by transposing the events and summing unused coordinates. Absent cells have zero mass.

## Sampled ballots in Section 4

The observations for Proposition 12 are the first $J$ names on each fresh draw. This is a different experiment from knowing exact tables. The draw law is fixed and sampling is with replacement. The finite proof permits individual probability weights and any positive number of draws.

* [SampleChoice](lean/SampleChoice.lean) proves existence of a threshold $\theta$ for the scaled cumulative scores $q$. Initially solve $\sum_i(q_i-\theta)_+=\lambda$, then increase the threshold if necessary to keep $q_i-\theta\le K$. Put any excess mass on a maximum score. `predict` selects a balanced pair as a function of the scores, including on ties.
* [SampleStep](lean/SampleStep.lean) proves that this choice maximizes the stated regularized score. Its value is $\lambda\theta+\tfrac12\sum_i(q_i-\theta)_+^2$. Any threshold satisfying the cap gives an upper bound. The old threshold stays feasible after any nonzero increment that begins below the cap and stays within it. Substituting that threshold and expanding the positive part gives `capital_step`. This is a direct proof of the update estimate.
* [SignedUpdate](lean/SignedUpdate.lean) takes $K=2$. `online_regret` is (13), with zero increments when $y_i\ge1$ and the weaker one-sided size condition $\eta Z_i\le1$. It applies conditionally to the signed estimator in Section 4.2. The construction, expectation and range of that estimator remain written.
* For $K=1$ the actual prefix charge is `bill 1 J 0`. [SampleCost](lean/SampleCost.lean) proves the recursion with the extra $\eta/(2j^2)$ and telescopes residual squares to bound the linear return plus the quadratic error. [SampleDraw](lean/SampleDraw.lean) proves the cap condition for $0<\eta\le1$, the shortfall inequality with the tighter $1/(J+1)$ when $J<m$, and the per-draw upper bound on the increase of the maximized score.
* [SampleRun](lean/SampleRun.lean) represents independent sampling by iterating finite expectation, with the current prediction made before each draw. The first $T$ draws determine the output, so the continuation in the zero-draw case is immaterial. `accumulated_mass` gives $T\lambda$ on every sample. `reads_prefix` checks that changing any suffix, or any later draw, cannot affect the total prediction.
* [SampleExpected](lean/SampleExpected.lean) averages the single-ballot welfare inequality at the current scores. Inducting from an arbitrary initial score state yields `forecast_bound`. [SampleRule](lean/SampleRule.lean) normalizes the realized mean prediction plus the fixed padding and takes expectation over draws. `finite_sample` substitutes $\lambda=\sqrt{mV_{J,\eta}}$ and gives (14), normalized probabilities on every sample and the read guarantee. Welfare is averaged before forming the ratio.
* [SampleCompare](lean/SampleCompare.lean) proves $V_{J,\eta}\le V(0)+\eta$ by bounding the remaining error at rank $j$ by $\eta/j$. The same file proves that $V$ is 1-Lipschitz, including at zero.

The exact real optimization in Lean chooses a maximizing vector. No bit complexity for that choice, equality with a particular floating-point tie resolution, adaptive lower bound beyond identical-table invariance, or convergence rate from a finite numerical test is asserted.

