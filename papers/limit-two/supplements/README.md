# Technical supplements and dependency map

These are working proof notes supporting the assembled Polish manuscript in `../PL/main.tex`. Their opening status statements reflect the scope of each individual note and, in some cases, the order in which the argument was developed. They should be read together with this index and the current manuscript.

**Overall status: candidate proof requiring independent review.** A statement that an internal audit found no gap is a report of that audit, not a guarantee of mathematical correctness. None of these files is a Lean proof.

## Proposed rate improvement · 3 December 2026

The [Polish addendum](../PL/rate-PL.pdf) ([LaTeX](../PL/rate-PL.tex)) revisits Sections 9–13 of the manuscript and Sections 3–9 of the perturbed Mellin note. It tracks the dependence on the coefficient bound and identifies the uniformity assumptions needed for the proposed rate. The original notes below retain their original parameter choice.

## Current dependencies

| Step in the main manuscript | Detailed material | Role and scope |
|---|---|---|
| Section 3: critical comparisons | [research_source_0.txt](research_source_0.txt); [audit_critical_comparison_transfer_2026-12-01.md](audit_critical_comparison_transfer_2026-12-01.md) | The assembled argument needs only comparison through a fixed factor `exp(+-C)`. It does not import a `1+o(1)` estimate for arbitrary column-deleted minors. Section 3 of the manuscript includes the symmetric-power normalization used as input by the audit note. |
| Section 3: first-column cofactors | [structured_first_column_2026-12-01.md](structured_first_column_2026-12-01.md) | Canonical weights, arbitrary column subsets and critical cofactors. This note alone does not prove the limit. |
| Sections 4–5: the first theta mode | [firstmode_column_shape_2026-12-01.md](firstmode_column_shape_2026-12-01.md); [asymptotics_single_term.md](asymptotics_single_term.md) | Positive central integrals, reciprocal moments, normalized inverse-column coefficients and signs of the first-mode border vector. |
| Section 6: fixed integration deficits | [audit_critical_comparison_transfer_2026-12-01.md](audit_critical_comparison_transfer_2026-12-01.md), Sections 5–6 | The coarse fixed-factor extrapolation is the version used in the assembled proof. |
| Section 7: the actual border vector | [higher_schur_bridge_2026-12-01.md](higher_schur_bridge_2026-12-01.md); [perturbed_mellin_zero_count_2026-12-01.md](perturbed_mellin_zero_count_2026-12-01.md), Appendix A | Exact Geronimus identity and the subsequent coefficient bound (H1). The first inverse column and the border vector are distinct objects. |
| Section 8: Toda curvature | [firstmode_toda_curvature_2026-12-01.md](firstmode_toda_curvature_2026-12-01.md) | The curvature bound (H2), including `lambda_q`, uses the positive ensemble, differentiated tails and the coarse fixed-deficit comparison. The unfinished diagonal-coefficient direction mentioned in this note is not used by the final argument. |
| Sections 9–12: oscillations and zeros | [perturbed_mellin_zero_count_2026-12-01.md](perturbed_mellin_zero_count_2026-12-01.md) | As a standalone note this proves an implication conditional on (H1) and (H2). Sections 7 and 8 of the assembled manuscript supply the proposed derivations of those inputs. |
| Section 10: distant theta modes | [low_theta_transformed_modes_2026-12-01.md](low_theta_transformed_modes_2026-12-01.md); [Granica_2_dalsza_proba_2026-12-01.tex](Granica_2_dalsza_proba_2026-12-01.tex) | Additional bounds and the earlier unperturbed derivative analysis. The old text's then-open correction problem is addressed by the newer notes; the old text by itself does not establish the limit. |

## Historical statements and stronger intermediate claims

The final argument uses the coarse fixed-deficit inequality from the canonical-transfer audit. Stronger earlier extrapolation constants in `research_source_0.txt` or `higher_schur_bridge_2026-12-01.md` are not necessary inputs. Similarly, a uniform bound for every diagonal Jacobi coefficient `beta_j` is not required: the proof uses the imaginary spectral strip and the resolvent bound instead.

References within the notes to the "root agent" or a separately ongoing audit describe the working process at the time those notes were written. They are not references to an external referee report. The mathematical statements and dependencies are summarized in the main manuscript and the table above.

Three private Library links in the historical `research_source_0.txt` have been replaced with references to the included manuscript and audit note. The representation and positive-mass arguments used here are supplied in Sections 3–4 and 6 of the manuscript and Sections 4–5 of the canonical-transfer audit; strictness of the lower determinants is treated in Section 2 of the manuscript. A reader does not need access to the original chat or a private file account.

## Frozen earlier preprint

[preprint_v7_main_source.tex](preprint_v7_main_source.tex) is an exact copy of the earlier English source:

Jan Chojnacki, *Linear bounds for the integration order of the Riemann theta kernel*, version 7, 26 November 2026.

- Repository: `janchojnacki96-netizen/nuttall-r5-lean-proof`.
- Commit: `5630f672d20f595cc178eed5708ec485cab2788c`.
- Path: `papers/linear-bounds/EN/main.tex`.
- [Pinned upstream source](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/5630f672d20f595cc178eed5708ec485cab2788c/papers/linear-bounds/EN/main.tex).

This file documents the input representation and earlier results. It has not been rewritten to assert the new limit. The current candidate proof is the separate manuscript in `../PL/`.

The earlier preprint also describes historical numerical certificates and refers to files such as `upper/large.md`, `upper/DOWOD.md`, `verify_release.py`, and scripts under `small/`, `rank500/`, `historical32/`, and `determinants/`. Those belong to its own [original certificate archive at the same pinned revision](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/5630f672d20f595cc178eed5708ec485cab2788c/papers/linear-bounds/certificates.zip). They are not dependencies of the new analytic argument or part of its 32 algebra checks. Use that separate archive to replay all historical computations discussed in version 7.

## Algebraic replay

The script and its recorded result are in `../checks/`. The 32 rational checks are useful for index and sign errors in exact identities. They do not verify the critical comparison, the saddle analysis, or the final asymptotic conclusion.
