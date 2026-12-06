# Third-party sources

## Vendored packages

The [vendor inventory](../vendor/stochastic/provenance.json) identifies the
source repository, immutable revision and path for each adapted file. The
[license copies](../vendor/stochastic/licenses) reproduce the upstream
repository licenses. Source headers retain the original notices and credits,
including Raphael Coelho (MathFin), Rémy Degenne, Etienne Marion, Kexing Ying,
Greg Neustroev, Shehzad Hathi, Markus Himmel and Thomas Zhu (BrownianMotion),
and Rémy Degenne and Peter Pfaffelhuber (KolmogorovExtension4).

### MathFin material credited to Tamás Nagy

The pinned MathFin headers credit Raphael Coelho for the adaptations and
Tamás Nagy for the underlying Lean code. They give academic fair use as the
basis for reproducing Nagy's material. A permissive license for that code has
not been verified. The SSRN record lists rights reserved. These notices apply
to [DiscreteIto.lean](https://github.com/formal-applied-math/formal-mathfin/blob/99b836298731c432a6242fdb6cb51c1c97f37902/MathFin/Foundations/DiscreteIto.lean)
and [ItoLemma.lean](https://github.com/formal-applied-math/formal-mathfin/blob/99b836298731c432a6242fdb6cb51c1c97f37902/MathFin/Foundations/ItoLemma.lean).
The original work is Tamás Nagy, *From Itô to Black–Scholes: A Machine-Verified
Derivation in Lean 4* (2026). [SSRN 6336503](https://papers.ssrn.com/sol3/papers.cfm?abstract_id=6336503)

## Adaptations in LinearStochastic

The following modules retain Raphael Coelho's copyright and Apache-2.0 notice.
Their headers describe adaptations to the specified common filtration,
finite-coordinate setting or continuous paths. The upstream modules are under
`MathFin/Foundations/` at the [pinned MathFin revision](https://github.com/formal-applied-math/formal-mathfin/tree/99b836298731c432a6242fdb6cb51c1c97f37902/MathFin/Foundations).
The [license](MathFin-APACHE-2.0.txt) accompanies these adaptations.

| Local module(s) under `LinearStochastic/` | Upstream module(s) |
| --- | --- |
| CommonDriftModification | DriftProcessModification |
| CommonDriftPathwise | ItoIntegralProcessContinuousModification |
| CommonDriftPredictable | DriftProcessPredictable |
| CommonHorizonClamp, CommonHorizonRestriction | ItoIntegralProcessL2Infinite |
| CommonItoCLM | ItoIntegralCLM |
| CommonItoContinuous | ItoIntegralProcessContinuousModification, ItoIntegralProcessLocalMartingale |
| CommonItoContinuousVersion | ItoIntegralProcessLocalMartingaleGeneral |
| CommonItoCross, CommonItoIsometry | ItoIsometryAdapted |
| CommonItoL2 | ItoIntegralL2 |
| CommonItoLocality | ItoIntegralLocality |
| CommonItoPredictable | ItoProcessPredictable |
| CommonItoProcess | ItoIntegralProcess |
| CommonItoProcessGeneral | ItoIntegralProcessGeneral |
| CommonItoProcessMartingale | ItoIntegralProcessMartingale |
| CommonStepProcess | ItoIntegralBrownian |
| FiniteExponentialTotality, FiniteStepAbel, JointStepTotality | WienerExponentialTotality |
| JointMartingaleRepresentation | MartingaleRepresentation |
| JointStepRepresentation | DoleansStepRepresentation |
