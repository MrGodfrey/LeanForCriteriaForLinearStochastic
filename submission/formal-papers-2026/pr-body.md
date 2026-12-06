## Summary

- [x] Paper formalization for `formal-papers-2026`
- Source work: [arXiv:2610.14975v1](https://arxiv.org/abs/2610.14975v1), by Qi Lü and Yu Wang.
- Target package: `arxiv/2610.14975/`
- Main declarations:
  - `Papers.arxiv_2610_14975.LinearStochastic.RawCompleteClassification.classification`
  - `Papers.arxiv_2610_14975.LinearStochastic.UsualNullFeedbackTheorem.paper_theorem`
  - `Papers.arxiv_2610_14975.LinearStochastic.Palomar.classification`
  - `Papers.arxiv_2610_14975.LinearStochastic.Palomar.ito_unique`

## Licensing & Attribution

- [ ] I contribute the Lean code and accompanying documentation under Apache-2.0 and have signed the [Google CLA](https://cla.developers.google.com/).
- [x] The contribution used AI coding assistance; the package credits original sources. No AI tool is listed as a commit author or co-author.
- [ ] I am an author or copyright holder contributing my own arXiv-1.0 paper under the Google CLA.
- [x] The README and relevant source headers identify third-party software, original authors and Apache-2.0 adaptations.
- [x] The Git diff contains no raw paper sources, PDFs, or build caches.

## Verification Checklist

- [x] Full package compiled with Lean 4.36.0. The package source and dependency audit checked for unproved placeholders.
- [x] `runLinter` and `module-system` passed across all 473 implementation modules.
- [x] The official `axioms` check passed. Native summary:

```text
duplicate-declarations: checked 473 local modules and 11125 dependency modules; no duplicate declarations.
axioms: audited 7528 declaration(s) in [Papers]; all within foundational axioms [propext, Classical.choice, Quot.sound] + 0 valid PaperLib megatheorem(s).
axioms-used: ["propext","Classical.choice","Quot.sound"]
```

- [x] Source options, YAML validation, `doctor.py check-pr`, and `fix_lean_lint.py --check` passed on the committed package.
- The README gives the theorem mapping and formalization notes. See the scope below.

## Formalization Notes / Caveats

This draft is tied to the published arXiv:2610.14975v1. The theorem and source audit distinguishes the public PDF from the manuscript revision used by the original software. The classification is proved for positive state and noise dimensions and arbitrary natural control dimension. Section 4.1 uses exact arithmetic and includes the stopping test. Sections 4.2–4.3 of v1 also describe storage and operation bounds and a linear-quadratic experiment. Independent calculations reproduce the three rank cases and the reported graph values; the Lean development does not certify those complexity bounds or numerical outputs. The public manuscript version and the contributor's eligibility under the own-paper arXiv-1.0 route require confirmation before submission. The separately requested arXiv TeX archive was unavailable through the build environment.
