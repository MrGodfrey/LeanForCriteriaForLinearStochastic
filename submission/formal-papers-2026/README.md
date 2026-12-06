# Linear stochastic controllability · Formal Papers snapshot

This archive restores the exact package checked against [arXiv:2610.14975v1](https://arxiv.org/abs/2610.14975v1). The source revision of the original Lean project was [`5b32ce75`](https://github.com/MrGodfrey/LeanForCriteriaForLinearStochastic/tree/5b32ce75ac0ac90abb57dfa0c60ebda617f11647). The restored annual-repository commit is `02225c832e486f94609c135052b0c0261f9c6040`. Its only parent is the public [annual repository baseline](https://github.com/google-deepmind/formal-papers-2026/commit/1f8a86efbaa1a3f5b917a323a7593cb36ad7f6b1).

## Restore and check

From this original repository’s root, with Git, Python 3 and elan installed, choose a fresh sibling directory. The first command restores the commit and checks the bundle SHA-256, parent, paper tree and changed paths. The second runs all eight recorded checks using the package’s locked dependencies. Dependency setup requires network access or a populated Lean cache.

```sh
python3 submission/formal-papers-2026/package.py restore ../formal-papers-2610.14975
python3 submission/formal-papers-2026/package.py check ../formal-papers-2610.14975
```

The [receipt](receipt.json) records exact commands, exit codes, timestamps, output hashes, versions and dependency locks. The [logs](logs) contain the actual check outputs, including the full linter run. All eight commands exited with zero. The axiom check covered 7,528 declarations in 473 modules. It reported `propext`, `Classical.choice` and `Quot.sound`. The incremental bundle adds 480 files inside `arxiv/2610.14975`. The shared annual parent is supplied by Git when restoring the bundle.

## Changes in this original repository

The [native check receipt](original-checks.json) records the build on these adapted original sources. The original Brownian-channel declarations retain their argument order, instance requirements and names. They call the new finite-channel or arbitrary-index proofs. The original Itô uniqueness theorem now constructs the joint Brownian stochastic integral and uses equality on dense step processes. The native proofs also use general forms of the Hilbert coordinate estimate, positive-cone inequalities and a private Hölder step. The MathFin compatibility patch and provenance digest accompany the source change. Annual-package namespaces, structure packaging and linter-specific API changes are recorded separately in this archive. From `formalization/`, run `lake build` and `lake env lean audit/FiniteChannelInterfaces.lean` to check the native interfaces. The existing Palomar `Challenge` target contains two intentionally incomplete problem statements. Its `Solution` supplies the proved theorems.

## Mathematical correspondence

The v1 comparison covers 18 printed results and 126 directly cited names. Across all 433 registered declarations, 401 have matching types, 27 are verified after transporting the coordinate-independence proof, and five have dedicated two-way bridges. The top-level classification assumes positive state and noise dimensions. The general v1 storage and operation bounds have no proof in this package. The rank table and plotted values were reproduced by numerical calculation. A new edition requires its own scope review. The [declaration map](declaration-map.json) records the reviewed v1 result names and their correspondence. Qi Lü and Yu Wang’s v1 paper uses the arXiv non-exclusive distribution license. The author or copyright holder must personally confirm eligibility for the own-paper route before submission. Original Lean software and the audited MathFin, BrownianMotion and KolmogorovExtension4 sources carry Apache-2.0 notices. See the restored package README for the module-by-module provenance.

The [native-to-package replay](bridges/native-to-package/README.md) checks each of the 14 new original interfaces in both directions against the frozen package, including five changes in the position of a finite instance and one change in argument implicitness. The bridge scripts import real declarations from the two built projects. They check finite-channel hypotheses, probability-measure packaging, the two independence fields and 27 downstream signatures. The `helpers` scripts verify the implementation-helper changes and equality of computed values on arbitrary original instances. `bridges/bridge-source-map.json` identifies the original proof dependencies. To repeat the historical comparison, build the frozen source commit in a separate worktree. Start in this original repository’s root after restoring the package above.

```sh
ARCHIVE="$PWD/submission/formal-papers-2026"
OLD="$PWD/../LeanForCriteriaForLinearStochastic-reference"
git worktree add --detach "$OLD" 5b32ce75ac0ac90abb57dfa0c60ebda617f11647
export ORIGINAL="$OLD/formalization"
export CANDIDATE="$(cd ../formal-papers-2610.14975/arxiv/2610.14975 && pwd)"
(cd "$ORIGINAL" && lake build)
(cd "$CANDIDATE" && lake build)
bash "$ARCHIVE/bridges/replay-all.sh"
for name in Bridges BlocksDownstream DefinitionAudit; do
  bash "$ARCHIVE/bridges/helpers/replay.sh" "$name.lean" || exit 1
done
(cd "$CANDIDATE" && lake env lean --run "$ARCHIVE/bridges/helpers/Exported.lean" \
  .lake/build/lib/lean/Papers/arxiv_2610_14975/PalomarDefinitions.olean)
```

## Before submitting a new edition

The files [pr-title.txt](pr-title.txt) and [pr-body.md](pr-body.md) are v1 drafts. Wait for the new public edition, then verify its canonical arXiv link, version, license, theorem correspondence and open or existing PRs. Update the package metadata and draft for the verified edition, then rerun all eight checks on the exact new commit. The contributor personally completes any required rights confirmations and [Google CLA](https://cla.developers.google.com/). For this snapshot, the annual repository’s PR CI, CLA check and review have not run. [Pinned contribution guide](https://github.com/google-deepmind/formal-papers/blob/91adefe6461210c45db016e24d90cbff62062886/CONTRIBUTING.md) · [Annual submission repository](https://github.com/google-deepmind/formal-papers-2026)
