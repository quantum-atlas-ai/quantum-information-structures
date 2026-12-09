# QuantumInformationStructures

Lean 4 formalization of the quantum information structures research line: quantum error correction, entanglement and separability certificates, measurement and fidelity testing. This is a public snapshot exported from the QuantumAtlas open-question research repository. It contains only Lean sources, strict consumers and a short formalization note — no question cards, research drafts or internal review records.

- Package: `QuantumInformationStructures`; test library: `QuantumInformationStructuresTests`.
- Toolchain: `leanprover/lean4:v4.35.0`, `autoImplicit = false`.
- Dependency: the public [`qatlib`](https://github.com/quantum-atlas-ai/qatlib) library pinned at `724710d0eb110c0f5c28c9e1efa3a9e8f2c251d7` (with Mathlib, Physlib and other transitive dependencies). No private dependency.
- License: Apache-2.0; provenance and exact export changes are in [NOTICE](NOTICE).

## Contents

The repository has 197 library modules and 16 unique strict consumer files in ten research topics:

| Topic | Modules | Contents |
| --- | ---: | --- |
| `QecReproduction` | 113 | 15 Concepts, one Foundations and 97 OpenQuestions modules: channels and measurement, Naimark dilation, CSS/surface/toric/color/repetition/Shor codes, syndrome extraction and correction, noise thresholds and subsystem codes |
| `AmeEightQuquarts` | 1 | Exact marginal obstruction for one diagonal eight-ququart GHZ candidate; other candidates are not ruled out |
| `AmeFourSixLevels` | 4 | Compatibility imports re-exporting the public `Qatlib.Papers.PandyaAME26` data, state, 36-officer and exact certificates |
| `AbsolutePptSpectrum` | 13 | Exact arithmetic certificates for 3×3 Hildebrand blocks, kernels and a rational boundary spectrum |
| `NptWerner8` | 12 | Finite tensors, Choi representations and kernel-contraction computations for eight-dimensional Werner/NPT certificates |
| `PPTCompositionReconstruction` | 1 | Simultaneous rank-one decomposition of a PPT pair of block matrices, with a Schur remainder |
| `ReeQubitFormula` | 1 | Explicit forward-root certificate on one two-qubit REE slice |
| `StrongEntropyDecomposition` | 20 | Conditional-entropy comparisons, classical fiber lifts, concentration, matrix-log counterexamples and general-state bridges |
| `TolerantHypergraphCertification` | 27 | Disjoint/mixed finite protocols, divergence bounds, physical matrices and adaptive decisions for tolerant hypergraph certification |
| `FidelityTestingAdaptivity` | 5 | One-copy, multi-copy, coupled and adaptive fidelity-testing models with classical gap bounds |

The actual hypotheses and uncovered boundaries are recorded in [docs/formalization.md](docs/formalization.md). Eleven consumers belong only to this line; five were split from shared consumers. The recursive review added the three nested generated QEC consumers (`Check`, `DecoderTables` and `GeneratedFromCertificates`) and `AmeFourSixLevelsConsumer`, which imports only the public Pandya dependency. `AxiomAudit.lean` audits every library theorem at compile time and permits only `propext`, `Classical.choice` and `Quot.sound`.

## Build

```bash
lake exe get_cache   # fetch the prebuilt outputs of the public library and its dependencies
lake build           # build the library and all strict consumers (including the axiom audit)
```

## Optional remote verification

For a small, complete module closure, [Qatlib Lean Verification](https://lean-lsp.qatlas.chenzhaoyun.com) can run a remote build and independent axiom audit. Follow the [shared guide](https://github.com/quantum-atlas-ai/qatlib-tools/blob/main/docs/en/verification.md#remote-verifier) to confirm that this repository's Qatlib `rev` is supported and that the requested revision, `effective_revision`, and active `/healthz` revision satisfy the documented mapping. Do not submit when the revision is unsupported or the mapping is inconsistent. Only `passed` with an actual `AXIOM_AUDIT_OK` diagnostic counts as success. Remote verification does not replace the full build above or this repository's CI.

## Maintenance

This is a snapshot frozen at the source commit recorded in `NOTICE`. The QEC modules retain their legacy `QecReproduction.*` namespace: `Qatlib.Concepts.RealMeasurement.*` is a different API, not an FQN-identical duplicate. Four Pandya compatibility modules and their strict consumer, two RelativeEntropy modules and one NPT consumer use the corresponding public Qatlib interfaces. Later increments and public-library backfills must check actual FQNs and strict consumers rather than approximate short-name matches.
