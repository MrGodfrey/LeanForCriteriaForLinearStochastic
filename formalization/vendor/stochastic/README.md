# Stochastic-analysis compatibility sources

This Lake package targets Lean 4.36.0 and Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Build it through the enclosing
`formalization/` project. Its manifest shares the enclosing project's external
package directory.

| Upstream project | Source revision | Vendored modules |
| --- | --- | ---: |
| MathFin | [99b8362](https://github.com/formal-applied-math/formal-mathfin/tree/99b836298731c432a6242fdb6cb51c1c97f37902) | 38 |
| BrownianMotion | [5c2a915](https://github.com/RemyDegenne/brownian-motion/tree/5c2a915460b5616089741b52c1d7fe9ed1b37b23) | 46 |
| BrownianMotion | [0d5b6eb](https://github.com/RemyDegenne/brownian-motion/tree/0d5b6eb928e616d3b1f774ad7d233c167d9f42c9) | 7 |
| KolmogorovExtension4 | [7d76e18](https://github.com/RemyDegenne/kolmogorov_extension4/tree/7d76e184c3d2138a2741baf923b57e9a01b9cf25) | 3 |

The four BrownianMotion files named `DoobLpCore`, `LocalMartingaleCore`,
`OptionalSamplingCore` and `UniformIntegrableCore` come from the respective
unsplit modules at `5c2a915`. Their companion modules retain material from
`0d5b6eb`, including eight upstream proof placeholders. The import aggregators
`BrownianMotion.lean`, `KolmogorovExtension4.lean` and `MathFin.lean` are local.
For a theorem's proof dependencies, inspect its elaborated declaration and
transitive axioms at the commit being verified.

## Source, attribution and reproduction

The [inventory](provenance.json) records each vendored file's upstream commit
(via its package key), upstream path, upstream SHA-256 and local SHA-256.
It records the two local implementations and three local import aggregators
separately. For a byte-level replay in a fresh directory, copy the upstream
bytes at each `upstream_path` to the
corresponding local `path`, checking `upstream_sha256`. This uses the unsplit
upstream source as the starting file for each Core. Apply the zero-context
[compatibility patch](compatibility.patch) with `patch --fuzz=0 -p1`, then check
`ported_sha256`. The patch contains the changes to the 94 vendored modules.

Original file-level authorship and copyright notices are retained. All three
upstream repositories supply Apache-2.0 license files, reproduced in
[licenses](licenses). The local Apache-2.0 implementations of
`MathFin.Foundations.DiscreteIto` and `MathFin.Foundations.ItoLemma` preserve
the MathFin interfaces for the discrete Taylor identity and the Itô drift
coefficient. See the [mathematical and historical credits](../../licenses/NOTICE.md).
