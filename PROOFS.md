# Correspondence between the paper and Lean

All declarations below use the namespace `JointRanks`. The [build order](lean/modules.txt) is a full source inventory. The first section lists every numbered theorem of the paper with its Lean statement. The later sections follow the finite guarantees step by step. Their entry points are [displayed_bound](lean/TablePrice.lean) together with [table_guarantee](lean/TableRule.lean), and [finite_sample](lean/SampleRule.lean). The paper numbers in this guide refer to the text dated 21 December 2026.

## The theorems of the paper

### What is being measured

[Reading](lean/Reading.lean) defines the sampling model. A `Tree` asks for one position of one draw at a time, and each question may depend on all earlier answers. A leaf is a lottery. A `Rule` is a finite random choice of trees. `guarantees` says that on every electorate with n voters and all compatible utilities the best welfare is at most F times the expected welfare. The expectation covers the draws, the random seed and the lottery. `distortion` is the infimum of the factors F that some rule attains for every n, where the rule may depend on n.

| Paper | Lean |
|---|---|
| S(m,T,d) | `Reading.drawCost m T d` |
| S(m,T) | `Reading.sampleCost m T` |
| U(m,N) | `Reading.readCost m N` |
| S(m,T,d) for rules that fix all positions before the first answer | `Reading.earlyDraw m T d` |
| D_{m,d} | `Reading.tableCost m d` in [DataCost](lean/DataCost.lean) |
| D_{m,d} when all head-to-head totals are supplied too | `Reading.pairCost m d` |
| D_{m,d}(n) and D(m,n) | `Reading.sizedCost K n` in [SizedCost](lean/SizedCost.lean), where K is the family of totals that the rule sees |
| the function 𝓗(μ) before Theorem 31 | `Templates.share μ` in [Templates](lean/Templates.lean) |
| the order u_x of Theorem 6 | `Degree.reach d x` in [DegreeRate](lean/DegreeRate.lean) |
| A, D(x) | `Degree.excess m T d`, `Degree.leading m d x` in [ShortUpper](lean/ShortUpper.lean) |

Limits are stated along an arbitrary filter, so they cover every sequence and subsequence of parameters. The number C is `V 0`.

### Statement by statement

| Paper | Lean statements |
|---|---|
| Section 1, the integral for C, its digits and the table of limits | [constant_integral](lean/Stationary.lean), [constant_digits and transition_table](lean/Decimals.lean) |
| Theorem 1 | [table_limit](lean/TableLimit.lean), [pair_limit](lean/PairLimit.lean) with head-to-head totals |
| Corollary 2 | [table_few, table_middle and table_iff](lean/TableLimit.lean) |
| Theorem 3, order | [sample_order](lean/UniformOrder.lean) |
| Theorem 3, constants | [one_draw and few_draws](lean/SampleLimits.lean), [sample_large](lean/LargeLimits.lean) |
| Theorem 3, last equivalence and strict gap | [sample_iff and sample_liminf](lean/StrictGap.lean) |
| Consequences for m^β draws, a fixed number of draws and the second ballot | [power_draws, fixed_draws and second_ballot](lean/SampleLimits.lean) |
| Theorem 4, order | [front_order](lean/LateOrder.lean), with the upper bound for positions chosen in advance |
| Theorem 4, parts (i), (ii), (iii) | [few_reads](lean/FewReads.lean), [limited_draws](lean/MatchLimits.lean), [draws_iff](lean/FullDraws.lean) |
| Theorem 5 | [read_order_all](lean/UniformOrder.lean), [budget_small and budget_medium](lean/BudgetLimits.lean), [budget_large](lean/LargeLimits.lean), [budget_iff, power_reads_low and power_reads_high](lean/StrictGap.lean) |
| Theorem 6, two-sided bound | [sharp_lower](lean/SharpLower.lean), [short_upper](lean/ShortOrder.lean), [leading_two](lean/ShortLimits.lean) |
| Theorem 6, sharp case and Propositions 25 and 26 | [sharp_upper and sharp_limit](lean/SharpUpper.lean) |
| Theorem 6, many draws, and the threshold log 4 after it | [many_draws and threshold_iff](lean/ShortLimits.lean) |
| Theorem 7, without the running time | [limited_reads, limited_table and enough_power](lean/LimitedReads.lean) |
| Proposition 8 | [accuracy_ratio, level_unique and level_limit](lean/Accuracy.lean) |
| Corollary 9 | [table_precision, sample_precision and sample_middle](lean/SampleAccuracy.lean) |
| Proposition 12 | [finite_sample](lean/SampleRule.lean) |
| Propositions 15, 16, 21 and 24 | [match_upper](lean/MatchUpper.lean) with [limited_draws](lean/MatchLimits.lean), [scale_lower](lean/DiluteLower.lean), [sample_liminf](lean/StrictGap.lean), [short_upper](lean/ShortOrder.lean) |
| Theorem 28 | [size_order and size_limit](lean/SizeTheorem.lean) |
| Theorem 29, corrected first part | [few_lower, few_strict and few_voters](lean/FewVoters.lean) |
| Theorem 31, finite bound | [sized_upper and sized_upper_full](lean/TemplateUpper.lean) |
| Theorem 31, part (i) | [population_limit](lean/PopulationLimit.lean), [share_lt](lean/ListStrict.lean), [share_eq_one and edge_bounds](lean/Plateau.lean) |
| Theorem 31, part (ii) | [population_middle and population_iff](lean/PopulationLimit.lean) |
| The finite programs for 𝓗 and their error | [program_value and program_error](lean/ProgramValue.lean), for the program defined in [FiniteProgram](lean/FiniteProgram.lean) |
| The end of the plateau, μ_* = 1 − P | [edge_eq](lean/EdgeTail.lean) |
| Proposition 32 | [tables_predict and split_overlap](lean/TopPredict.lean), [sum_sharp and field_sharp](lean/CodeSharp.lean) |
| Lemma 33 | [rigidity](lean/Rigidity.lean) |
| Theorem 34 | [separation_iff, separation_sharp and separation_fixed](lean/SeparateLimit.lean), [extreme_predict](lean/SeparatePredict.lean) |
| The case n = m after Theorem 34 | [separation_equal](lean/SeparateEqual.lean) |

### Theorem 29

The published first part says that D_{m,d}(n) = n when n² ≤ m+1. This is false for every n ≥ 2. The proof takes n different favorites and says that each favorite's column sums to one. The other n−1 voters also give the favorite a share, so the column sums to 1 + (n−1)/(m−n+1). For n ≥ 2 voters and 1 ≤ d ≤ m, `few_strict` constructs a rule with a factor below n. For n(n−1) ≤ m, `few_lower` proves the lower bound n(m−n+1)/m, whatever totals the rule sees. Together they give

$$
   n\,\frac{m-n+1}{m} \le D_{m,d}(n) < n .
$$

The leading term n is therefore still correct when n = o(√m).

The second part of Theorem 29 is a lower bound for fixed or growing d at every electorate size n much larger than √m, by way of Lemma 30. It is not formalized. The cases that the other theorems need are covered by `population_middle` and `population_iff`, whose proofs do not use it.

### Where the Lean proof takes another route

* **Theorem 1, lower bound.** The elections that hide a name are laws with real weights, in the files from [HideWeight](lean/HideWeight.lean) to [HideLists](lean/HideLists.lean). [RealLaw](lean/RealLaw.lean) and [RationalNear](lean/RationalNear.lean) pass to finite electorates, and [TableHard](lean/TableHard.lean) to exact tables.
* **The strict gap in Theorem 3.** [GapElection](lean/GapElection.lean) uses many copies of one design, each with a hidden bit. [GapBound](lean/GapBound.lean) bounds every rule on these elections, and [GapDesign](lean/GapDesign.lean) with [GapChoice](lean/GapChoice.lean) fixes the design and the constants.
* **Theorem 6, sharp case.** One rule covers both Proposition 25 and Proposition 26. It learns a reserve by the online update from a first group of draws, and pays for the deep ranks separately. See [ReserveRule](lean/ReserveRule.lean), [ReserveCover](lean/ReserveCover.lean), [SharpPlan](lean/SharpPlan.lean) and [SharpUpper](lean/SharpUpper.lean).
* **Theorem 31, part (ii).** The lower bound repeats one finite collection of lists that is nearly optimal for 𝓗 at a small budget, so it follows from the construction for part (i). It replaces the cycling construction and needs no part of Theorem 29. See `share_curve` and `many_lower` in [PopulationLimit](lean/PopulationLimit.lean).
* **The finite programs.** A kind of name records how often the name occurs at each rank of each kind of list. This is finer than the pairs of amounts in the paper and gives the same value.

### What is not formalized

* The second part of Theorem 29, with Lemma 30.
* Every statement on running time, storage or bit complexity: the polynomial-time clauses of Theorems 1 and 7, the explicit table expansion and the floating-point programs.
* The remark in Section 10.4.4 that P can be computed from finite programs like those for 𝓗. The theorems do not use it.

The numbered lemmas that are missing from the table above are steps of the written proofs. The Lean files prove what the theorems need, which is not always the lemma as stated in the paper.

## The variational problem in Section 2

| Step | Lean result | Meaning |
|---|---|---|
| 1 | [step_upper and step_attained](lean/OneBallot.lean) | For available mass z, y is mass left and z−y is spent at rank j. Optimize the present return plus the quadratic continuation. The maximizing residual is positive if z is positive. |
| 2 | [optimal](lean/FiniteLists.lean) | The recursive score spends one list entry and advances one rank. Starting at z=1 gives the sum of each entry times its remaining mass divided by its rank, plus L times final residual squared. At the cutoff no nonnegative suffix can improve the empty suffix. The bounds and attainment include every feasible finite length. |
| 3 | [finite_value and zero_bracket](lean/Value.lean) | V is the supremum of these scores. Truncating at n is exact when 2(n+1)L ≥ 1. For L=0 the two finite recursions use terminal coefficients zero and 1/(2n). |
| 4 | [rational_value and rational_bracket](lean/Exact.lean) | Casting the rational computation into the reals gives those same real-value theorems. |
| 5 | [certified](lean/Precision.lean) | For n positive, the precise remaining computation is narrow n w = true. It implies that the true V(0) lies between the lower rational and that rational plus w. |

The Lean evaluator runs that Boolean at n=1200 with w=10⁻⁵⁷. The same predicate rejects n=20 and zero width. This large closed evaluation is external to the kernel proof. Read [interface.py](interface.py) to see the comparison with independent rational iteration and continuants in [transition.py](examples/transition.py). For the seven transition rows c=k/4, L=2/k² and n=floor(k²/4). Lean checks the cutoff and outputs the numerator and denominator. The Python reader checks every exact value, rejects a missing or duplicate row, a changed value and a changed depth, and recomputes both endpoints at each tested depth. The approximate final column has no proof role.

The interval concerns V(0) as defined by the optimization. [constant_integral](lean/Stationary.lean) proves that V(0) is half the exponential integral in the paper. The ten digits of C and the table of limits in Section 1 are proved in the kernel in [Decimals](lean/Decimals.lean), at a smaller depth. No numerical example is an assumption in finite_value or zero_bracket.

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

[AdaptiveRead.lean](lean/AdaptiveRead.lean) fixes the random seed of a procedure and represents the requests by a finite decision tree. Each node can query any rank on any draw, including one visited earlier. A leaf returns a real payoff. Each branch may prescribe at most d distinct rank and answer pairs per draw. A repeated identical request adds no new pair. The history of each draw has a product probability because draws are independent. The proof handles incompatible answers by giving them zero mass. The theorem `interleaved` gives equality of expected payoff under two ballot laws with identical tables. Winner indicators recover output probabilities. [Reading](lean/Reading.lean) averages over the random seed. The quantitative lower bounds for limited draws need likelihood estimates in addition. They are in the files listed for Theorems 3 to 6 above.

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

To apply this proof, supply $1\le d\le m$, a nonnegative mass function summing to one, and compatible utilities. Every rival's welfare is bounded by the returned price times the lottery's welfare. Since total welfare across candidates is one, some rival has positive welfare and the lottery has positive welfare too. Passing to the distortion ratio is then elementary. Invariance guarantees a function of the tables. The asymptotic claim in Theorem 1 is `table_limit`. The explicit expansion algorithm and its bit complexity have written arguments only.

### One round, Section 3.4

For $abc, acb, cab$ with equal mass, $d=1$, $\lambda=1$, $m=3$, one has $r=0$, $J=3$ and $s_j=1$. With initial weights one, the charge is $2/(3j)$. The expected charges $5/9,7/27,11/27$ round up to $2/3,1/3,2/3$. The new weights are proportional to $11,10,11$. [ballots.py](tests/ballots.py) computes these first means by the polynomial recurrence and compares the ordered-tuple expansion in [rank_tensors.py](examples/rank_tensors.py). The implementation multiplies each weight by the same extra factor $m^2$ at each step. This leaves the next normalized vector unchanged. Its tally stores occupants of sets of positions, obtained from rank assignments by transposing the events and summing unused coordinates. Absent cells have zero mass.

## Sampled ballots in Section 4

The observations for Proposition 12 are the first $J$ names on each fresh draw. This is a different experiment from knowing exact tables. The draw law is fixed and sampling is with replacement. The finite proof permits individual probability weights and any positive number of draws.

* [SampleChoice](lean/SampleChoice.lean) proves existence of a threshold $\theta$ for the scaled cumulative scores $q$. Initially solve $\sum_i(q_i-\theta)_+=\lambda$, then increase the threshold if necessary to keep $q_i-\theta\le K$. Put any excess mass on a maximum score. `predict` selects a balanced pair as a function of the scores, including on ties.
* [SampleStep](lean/SampleStep.lean) proves that this choice maximizes the stated regularized score. Its value is $\lambda\theta+\tfrac12\sum_i(q_i-\theta)_+^2$. Any threshold satisfying the cap gives an upper bound. The old threshold stays feasible after any nonzero increment that begins below the cap and stays within it. Substituting that threshold and expanding the positive part gives `capital_step`. This is a direct proof of the update estimate.
* [SignedUpdate](lean/SignedUpdate.lean) takes $K=2$. `online_regret` is (13), with zero increments when $y_i\ge1$ and the weaker one-sided size condition $\eta Z_i\le1$. It applies conditionally to the signed estimator in Section 4.2. The estimator of Section 4.2 itself is not formalized. The Lean proof of Theorem 7 uses the rule in [LimitedReads](lean/LimitedReads.lean) instead.
* For $K=1$ the actual prefix charge is `bill 1 J 0`. [SampleCost](lean/SampleCost.lean) proves the recursion with the extra $\eta/(2j^2)$ and telescopes residual squares to bound the linear return plus the quadratic error. [SampleDraw](lean/SampleDraw.lean) proves the cap condition for $0<\eta\le1$, the shortfall inequality with the tighter $1/(J+1)$ when $J<m$, and the per-draw upper bound on the increase of the maximized score.
* [SampleRun](lean/SampleRun.lean) represents independent sampling by iterating finite expectation, with the current prediction made before each draw. The first $T$ draws determine the output, so the continuation in the zero-draw case is immaterial. `accumulated_mass` gives $T\lambda$ on every sample. `reads_prefix` checks that changing any suffix, or any later draw, cannot affect the total prediction.
* [SampleExpected](lean/SampleExpected.lean) averages the single-ballot welfare inequality at the current scores. Inducting from an arbitrary initial score state yields `forecast_bound`. [SampleRule](lean/SampleRule.lean) normalizes the realized mean prediction plus the fixed padding and takes expectation over draws. `finite_sample` substitutes $\lambda=\sqrt{mV_{J,\eta}}$ and gives (14), normalized probabilities on every sample and the read guarantee. Welfare is averaged before forming the ratio.
* [SampleCompare](lean/SampleCompare.lean) proves $V_{J,\eta}\le V(0)+\eta$ by bounding the remaining error at rank $j$ by $\eta/j$. The same file proves that $V$ is 1-Lipschitz, including at zero.

The exact real optimization in Lean chooses a maximizing vector. No bit complexity for that choice, equality with a particular floating-point tie resolution or convergence rate from a finite numerical test is asserted.

