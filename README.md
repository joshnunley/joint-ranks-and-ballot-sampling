# How much of a ballot must stay together?

**Welfare guarantees from counts and sampled ballots** · Verification companion to Joshua Nunley's paper. OpenAI Codex developed the mathematics, the written proofs and the verification programs under the author's direction. Claude (Anthropic) formalized the asymptotic theorems, the lower bounds and the results on electorate size and prediction in Lean (189 of 231 modules), working from the written proofs by Codex, which wrote the remaining modules. The manuscript is distributed separately.

How much can a voting rule guarantee if it knows the joint distribution of the ranks of each set of $d$ candidates? And what if it has to draw voters and read the first $J$ positions instead? The experiment matters. An exact joint distribution of two ranks contains far more information than a head-to-head total.

The Lean files prove the paper's theorems from the definitions of ballots, utilities, voting rules and draws. The two exceptions are listed under [Limits](#limits).

| Question | Start here | What is proved |
|---|---|---|
| What do tables of order d guarantee? | [table_limit](lean/TableLimit.lean), [pair_limit](lean/PairLimit.lean) | Theorem 1 and Corollary 2, upper and lower bounds with the exact leading constant. |
| How many ballots replace the whole electorate? | [sample_order](lean/UniformOrder.lean), [sample_iff](lean/StrictGap.lean) | Theorem 3, with adaptive reads and the strict gap at every fixed multiple of √m. |
| How do draws trade against positions per draw? | [front_order](lean/LateOrder.lean), [draws_iff](lean/FullDraws.lean), [budget_iff](lean/StrictGap.lean) | Theorems 4 and 5. |
| When do limited draws replace a table? | [sharp_lower](lean/SharpLower.lean), [sharp_limit](lean/SharpUpper.lean), [limited_reads](lean/LimitedReads.lean) | Theorems 6 and 7, without running times. |
| How many voters are needed? | [size_limit](lean/SizeTheorem.lean), [population_limit and population_iff](lean/PopulationLimit.lean) | Theorems 28 and 31. |
| What do the tables say about the first names? | [tables_predict](lean/TopPredict.lean), [separation_iff](lean/SeparateLimit.lean) | Proposition 32 and Theorem 34. |
| What can the table rule guarantee for given m and d? | [table_guarantee](lean/TableRule.lean), [displayed_bound](lean/TablePrice.lean) | The finite price bound in (12) for every compatible voter utility assignment. |
| What can a finite sample guarantee? | [finite_sample](lean/SampleRule.lean) | Proposition 12 for the specified maximizing update, with welfare averaged over independent draws. |
| What is the value of a ballot? | [Value](lean/Value.lean), [constant_integral](lean/Stationary.lean), [Precision](lean/Precision.lean) | The recursion, the integral for C and rational bounds. The large width test runs outside the kernel. |

The [proof guide](PROOFS.md) lists the Lean statement for every numbered theorem. It also explains a correction. The first part of Theorem 29 in the version of 21 December 2026 is false for two or more voters, and [few_voters](lean/FewVoters.lean) proves the corrected bounds.

[Proof guide](PROOFS.md) · [Run and audit](VERIFY.md) · [Module order](lean/modules.txt) · [Lean and kernel record](records/lean.log) · [Exact ballot checks](records/ballots.log) · [Draw checks](records/draws.log) · [Other programs](records/examples.log)

### Reproduce the checks

Install the pinned Lean toolchain through elan. With Bash, Git and Python 3.10 or later, obtain the pinned dependencies and Mathlib cache once from the repository root.

```sh
lake exe cache get
```

With the dependencies provisioned, the complete replay is one command.

```sh
python3 -B replay.py
```

The replay uses the Python standard library. It checks file digests, runs deliberate corruption tests, compiles into an empty temporary directory, checks named axiom reports and the combined import, replays the compiled project through the Lean kernel, compares exact arithmetic and runs all examples. [VERIFY.md](VERIFY.md) gives the alternative for an existing read-only dependency tree.

### Limits

Two parts of the paper are not formalized. The first is the lower bound for a prescribed number of voters at general orders, which is the second part of Theorem 29 together with Lemma 30. The second is every statement on running time, storage or bit complexity, including the polynomial-time clauses of Theorems 1 and 7. The executable examples are illustrations or independent tests. The floating-point implementation is not formally verified.
