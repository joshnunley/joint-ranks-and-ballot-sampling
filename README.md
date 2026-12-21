# How much of a ballot must stay together?

**Welfare guarantees from counts and sampled ballots** · Verification companion to Joshua Nunley's paper. OpenAI Codex developed the mathematics, proofs and verification programs under the author's direction. The manuscript is distributed separately.

How much can a voting rule guarantee if it knows the joint distribution of the ranks of each set of $d$ candidates? And what if it has to draw voters and read the first $J$ positions instead? The experiment matters. An exact joint distribution of two ranks contains far more information than a head-to-head total.

| Question | Start here | What is established |
|---|---|---|
| What is the value of a ballot? | [Value](lean/Value.lean), [Precision](lean/Precision.lean) | Exact finite recursion at positive terminal cost and rational bounds at zero. The large width test runs outside the kernel. |
| Can two electorates with the same tables lead to different decisions? | [same_rule](lean/Electorates.lean) | With the stated tie rule they give the same price and lottery, even with different numbers of voters. |
| What can the table rule guarantee? | [table_guarantee](lean/TableRule.lean), [displayed_bound](lean/TablePrice.lean) | The finite price bound in (12) and the welfare comparison for every compatible voter utility assignment. |
| What can a finite sample guarantee? | [finite_sample](lean/SampleRule.lean), [sampling_limit_bound](lean/SampleCompare.lean) | Proposition 12 for the specified maximizing update, with welfare averaged over independent draws. |
| Which adaptive reads preserve equality? | [interleaved](lean/AdaptiveRead.lean) | A fixed finite decision tree has equal expected payoff on identical tables if it respects the per-draw budget, even when it revisits earlier draws. |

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

The proof of the sharp asymptotic minimax result still uses written mathematics. In particular the matching lower elections, likelihood bounds for adaptive sampling, effective-order transitions, finite-electorate limits, stability and top-set results are outside the verified finite upper bounds. Equation (13) for signed updates is proved under its increment hypotheses. The estimator satisfying those hypotheses is treated in the paper. The executable examples are illustrations or independent tests. Neither the storage and bit complexity argument nor the floating-point implementation is formally verified.
