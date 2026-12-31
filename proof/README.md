# The minimum ranked Find-Any score is 0.818310

**QArena leanqprog · verifier 73a0623cae22 · 30 December 2026 · @dsouvage**

The same proof applies to the 121 ranked Find-Any instances in [cells.csv](cells.csv). Each row identifies the instance file by SHA-256 and links its accepted Google DeepMind construction. There is no claim about the separate arcsin problem.

| Quantity | Value | Evidence |
|---|---|---|
| Lower bound on the submitted ratio R | 1/2 + 1/π | [Robert Kadlec’s theorem](https://hexagonmath.org/pdf/2611.01127v2) and the Lean replay below |
| Minimum of ceil(10⁶ R) | 818310 | [Certified.lean](Certified.lean), RankedFindAny.lowest_possible |
| Accepted upper ratio | 514159265358979323847 / 628318530717958647692 | [QArena’s published result](https://qarena.ai/b/leanqprog) for [Shirobokov et al.](https://arxiv.org/abs/2611.09822v3) |
| Ceiling of 10⁶ times that ratio | 818310 | RankedFindAny.upper_units and [check.py](check.py) |
| Exact leaderboard cost | 81831/100000 | [All 121 accepted entries](cells.csv), including [#1](https://qarena.ai/b/leanqprog/s/1), [#51](https://qarena.ai/b/leanqprog/s/51) and [#121](https://qarena.ai/b/leanqprog/s/121) |

The lower bound is a prior result of **Robert Kadlec**. **Google DeepMind and Shirobokov et al.** retain the construction credit. The QArena score theorem, correspondence, instance audit, replay tooling and separate argument here are by @dsouvage, with OpenAI Codex assistance. This is one family-level certificate. Eligibility and attribution for QArena proof credit are for QArena to determine.

## How the primary Lean proof covers the verifier

The [pinned challenge](https://github.com/google-deepmind/formal-quantum-computation/blob/a88de8ff65d78af564b2373088ca369dc95f6547/QuantumComputationSpecs/Algorithms/Grover.lean) defines the grid, marking oracles, average cost predicate and parallel search scale. [freeze.py](freeze.py) checks the full file against the challenge hash and keeps the definition prefix through groverGrid, then closes the namespace. All placeholder declarations, including the goals, are omitted. The build uses a clean module search path. No proposed solution is assumed inside that module.

[Certified.lean](Certified.lean) quantifies over the four allowed declarations and the claims any accepted file must establish. An arbitrary accepted file supplies the following parameters.

| Lean parameter | Frozen declaration |
|---|---|
| cells, w, C, R | groverFindAnyCells, groverFindAnyQubits, groverFindAnyCircuit, groverFindAnyRelCost |
| onGrid | groverFindAnyCells_mem_grid |
| correct | groverFindAny_correctness with groverFindAnyProgram unfolded |
| cost | groverFindAny_rel_cost with the same unfolding |
| claim | The submitted cell evaluates to true |

An explicit claim already implies nonemptiness, so the theorem works without the additional nonempty hypothesis. The circuit may depend on n, m and k. Its width, number of control steps, measurements, tests and nested loops are unrestricted within the upstream type. The output is the integer required by the original probability-one postcondition for **every** allowed set. The oracle is passed at compilation, and the cost is averaged uniformly over target sets with the original embedded-oracle accounting. No special treatment of the empty oracle or additional assumption on the stopping time is needed by the primary theorem.

The proof applies Kadlec’s [Universal.finite](Track2Grover/UniversalFindAny.lean) to every sufficiently large n using these exact declarations. His [Lower.tendsto_ratio](Track2Grover/LowerAnalysis.lean) takes the limit relative to vanillaFindAnyCost. The resulting bound exceeds 818309/10⁶ strictly by π < 3.141593. We prove the final ceiling inequality directly on the rational valued declaration. Submission number can only break ties and cannot improve the cost.

This route has **no finite-tree hypothesis**. It rebuilds all 26 modules supplying the two prior theorems from source. Their Git object IDs, together with the upstream license and notice, appear in [UPSTREAM.txt](UPSTREAM.txt). They match [Kadlec v1.0.1, commit 76b21403](https://github.com/Ikaro2023/quantum-lean-deepmind-benchmarks/tree/76b214031448d230d9524038addf8f159aa82c60/lean/track2_grover/Track2Grover). The proof of attainability uses QArena’s accepted baseline files as witnesses. The arithmetic which rounds the published exact ratio is rechecked here. No claim is made to have rebuilt 121 circuit submissions.

## Supplemental derivation

[proof.md](proof.md) gives a second route via a clipped overlap and a discrete convex potential. It handles unbounded running times by charging each error term to active probability. Its Lean modules are independent of the Track2Grover library.

* [Potential](Potential.lean), [Amortize](Amortize.lean) and [Frontier](Frontier.lean) prove the inequalities and telescoping argument for real inner-product spaces, including the realification of complex Hilbert spaces.
* [Average](Average.lean) checks the uniform incidence calculation, parallel union bound and terminal output count. [Score](Score.lean) and [Large](Large.lean) prove the strict finite-cutoff bound including the large-n quantifiers.
* [Bridge](Bridge.lean) checks the unit-trace result, oracle price, loop cost and correspondence to the frozen types. This supplemental route leaves the expansion of an arbitrary program into finite histories as the explicit PrefixExpansion hypothesis. Sections 2 and 3 of the written derivation supply the expansion. **The primary theorem does not import this route.**

## Replay instructions

Python 3.10+ with the standard library suffices for the arithmetic. From this directory run

```sh
python3 -I -B check.py
python3 -I -B check.py --bundle /path/to/qarena-leanqprog
```

The first command checks the manifest, the strict finite-cutoff margin and the accepted ratio with integer or rational arithmetic. The second checks all problem definitions and the hash of the [QArena verifier](https://qarena.ai/b/leanqprog/verifier). The 121 files are identical as JSON objects after removing the cell ID and the two integers. In verifiers/leanqprog.py the function finish ranks a Find-Any bound by its exact upward ceiling to millionths. Given public API snapshots saved as leanqprog_fa-mM-kK.json, the optional argument `--snapshots DIRECTORY` also verifies every linked submission number, baseline, score and ratio. Obtain each JSON from `https://qarena.ai/api/v0/leaderboard/leanqprog/INSTANCE` using the ID column in the manifest. The offline default checks the manifest as supplied. No sign-in is needed to inspect the entry links.

For the full proof use Linux, Git, Python 3.10+ and the official Lean 4.35.0 tools on PATH. The [DeepMind project](https://github.com/google-deepmind/formal-quantum-computation/tree/a88de8ff65d78af564b2373088ca369dc95f6547) must have its pinned dependencies and their compiled libraries in .lake/packages. This is the same revision as the QArena bundle. A fresh checkout can be prepared as follows, before running the offline replay.

```sh
git clone --branch discoveries https://github.com/google-deepmind/formal-quantum-computation.git fqc
git -C fqc checkout --detach a88de8ff65d78af564b2373088ca369dc95f6547
(cd fqc && lake exe cache get)
lean --short-version
python3 -I -B replay.py fqc --cross-check
```

An existing checkout can replace fqc. The script checks the source, Mathlib and Physlib commits. It uses Git to read the pinned project sources, then rebuilds the necessary QuantumComputation modules in a fresh temporary directory. The version pins are Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and Physlib `af04d60bcd7618af849ff511e0a19d77f709937e`. Keep the indicated Lean version on PATH in this directory too.

Omit `--cross-check` for Lean alone, or add `--primary-only` to skip the supplemental route. The optional cross-check uses leanexport on the declarations RankedFindAny.lowest_possible and RankedFindAny.upper_units, then runs nanoda_bin with a strict axiom allowlist and con-ron in verified mode. Only propext, Classical.choice and Quot.sound are needed. The checkers count different kinds of declarations, so their displayed counts differ. Our clean [replay log](replay.log) records 66 modules, 48,533 declarations checked by nanoda and 46,560 accepted by con-ron. Elapsed times and serialization digests can vary by build.

## Attribution and terms

* Robert Kadlec, [Formally Verified Asymptotic Optimality of Parallel Find-Any Search and Machine-Checked Benchmark Improvements in Lean 4](https://hexagonmath.org/pdf/2611.01127v2), November 2026. The 26 Lean files in Track2Grover are unmodified. The [Apache 2.0 license](Track2Grover/LICENSE) and [original notice](Track2Grover/NOTICE) are included. The notice describes his larger release.
* Wang Fang and Chris Heunen, [Weakly Measured Loops for Quantum Amplitude Amplification](https://arxiv.org/abs/2609.39621). Shirobokov et al., [DeepMind benchmark and construction](https://arxiv.org/abs/2611.09822v3). The extract created locally by freeze.py keeps the Google LLC license header and adds a line marking the truncation.
* The new material by @dsouvage is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Existing work and software retain their original terms and attribution. OpenAI Codex assisted with the research and implementation. Kiro Crew and Gemini helped examine assumptions about the public problem. No award or endorsement by QArena is implied.
