# The optimal Find-Any score across 121 cases

[Proof](proof/proof.md) · [Replay guide](proof/README.md) · [Lean theorem](proof/Certified.lean) · [All 121 cases](proof/cells.csv) · [QArena archive](https://qarena.ai/proofs/leanqprog/fa-m1-k1/find-any-dsouvage.zip)

One Lean theorem covers every ranked choice of parallel queries and marked items. The ratio is at least ½ + 1/π. Rounding upward at the verifier’s six-decimal precision gives 0.818310, which the submitted programs attain.

| QArena instance | Proved optimum | Construction | Verified (UTC) |
|---|---|---|---|
| [Find-Any family](https://qarena.ai/b/leanqprog/leaderboard?i=fa-m1-k1) | 0.818310 relative rounds | [Google DeepMind (121 cases)](proof/cells.csv) | 2026-12-30 |

Robert Kadlec proved the underlying lower bound. The contribution here is the Lean theorem connecting it to QArena’s scoring rule. Google DeepMind and Shirobokov and coauthors retain construction credit. QArena awards one family credit for the 121 cases.

## Verification

The score theorem uses Lean 4.35.0 with Mathlib and Physlib. The guide records the upstream dependencies, the assumptions behind the theorem and the replay commands.

The [proof directory](proof/) preserves all 46 files as QArena published them, including any original wording about pending review. [QArena](https://qarena.ai/u/dsouvage) lists the result under Proved Optimum.

Run `python verify_files.py` to check the file hashes. To compare against an independent download, run `python verify_files.py find-any-dsouvage.zip` with the archive in this directory. These commands check file integrity. Follow the replay guide for the mathematical checks.

## Attribution

Dylan Souvage ([@dsouvage](https://github.com/dsouvage)) prepared this proof with AI assistance. The archived materials identify the prior work, contributions and checks. The [license notes](LICENSE.md) cover reuse and third-party material.
