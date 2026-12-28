# Checking the formal proof

The proof uses Lean **4.33.1** (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib **v4.33.1** (commit `0df444a360eaa60ab8c11dca51a86af692955474`). The Lake manifest pins all nine dependencies. This directory includes 147 source files. All generated proof objects are built locally.

## Full replay

Run the commands from this directory with Git, Python 3.12 or newer and the Lean toolchain manager Elan available. The first two commands after the source check may download dependencies.

```sh
python3 -B check.py --files-only
lean --version
lake exe cache get
python3 -B check.py --prerequisites
python3 -B check.py --report replay.json
```

For an offline check with clean Git checkouts and built dependencies at exactly the pinned revisions, point `--packages` to their common parent. That directory should contain `mathlib` alongside the other eight packages. Have the pinned Lean toolchain available on the path.

```sh
python3 -B check.py --packages /path/to/.lake/packages --report replay.json
```

Choose a new report filename on each run. Keep the supplied manifest intact. A normal replay can take hours. The checker restricts Lean to two threads. It compiles in an empty temporary directory, clears inherited Lean search paths and uses only the new build and the dependency libraries. It discards the new build after verification.

The checker verifies the manifests and order of imports, builds the 147 modules and a separately generated module binding `steinitz_prism_full` to [the stated type](statement.txt), and reads eight axiom reports. It requires exactly `propext`, `Classical.choice` and `Quot.sound` for each. It replays each module with `leanchecker -v`. It then uses `leanchecker --fresh -v` on both `SteinitzPrism.Closing` and `RefereeIndependentCheck`, which cover the corollaries and the independent statement respectively.

Success prints `KERNEL_REPLAY_PASS`. The JSON report records the Lean version, dependencies, digests, commands and axiom sets. The flags `--files-only` and `--prerequisites` stop before compilation. The optional `--quick` compiles and checks the axiom reports, then stops before the kernel replays and records only `COMPILED`.

## Proof map

The main root in [Verify.lean](Verify.lean) imports 144 modules counting itself. The other three are `Uniform`, `AllLabels` and `Closing`. [modules.txt](modules.txt) gives the complete build order.

| Question | Files under [SteinitzPrism](SteinitzPrism) |
| --- | --- |
| Which sets realize the type? | `Incidence`, `Relabel`, `Unoriented` and `BodyInfimum` |
| What conditions must a minimizer satisfy? | `Insphere`, `Frame`, `VariationRate`, `VarComplete` and `FromMesh` |
| How does the cycle constrain the volume? | `SharpCycle`, `SharpGlobal`, `RegularCompetitor` and `SixCompetitor` |
| How is one side reduced to a quadratic? | `SharpLocal`, `BoxFormula`, `BoxShift` and `BoxLocal` |
| Where are the integer checks? | `PackCore` through `PackSound`, `BoxTables`, `BoxCover`, the ten `Cells` modules, `Cases6` and `Cases7` |
| Where is the contradiction? | `SharpAssemble` and `Nonattainment` |
| Why do sequences have limits of different type? | `LimitParabola`, `LimitSize`, `LimitSequence`, `LimitExclusion`, `LimitConclusion` and `BodyLimit` |
| Why are the geometric quantities intrinsic? | `FanMeasure`, `LebesgueBody`, `SupportPyramid`, `FaceContent` and `IntrinsicArea` |
| How is everything combined? | `BodyConclusion`, [Verify.lean](Verify.lean) and [Closing.lean](SteinitzPrism/Closing.lean) |

The ambient type is `ℝ × ℝ × ℝ`. Triangle areas and unit normals use the Euclidean dot product. The product metric and the Euclidean metric give equivalent Hausdorff convergence since the maximum norm is between the Euclidean norm divided by $\sqrt3$ and the Euclidean norm. Volume is the ambient product Lebesgue measure. The supporting-plane formula for surface area counts each plane once, including when labeled faces become coplanar in the limit.
