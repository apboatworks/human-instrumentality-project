# 人類補完計画 — Human Instrumentality Project

**Formal Specification and Verification in Lean 4**

SEELE — Committee for Human Instrumentality, Formal Verification Division

[![Local verification, 48 theorems checked](https://img.shields.io/badge/Lean_4.19.0-48_theorems_checked-39584b)](docs/verification-report.md)

> Unofficial fan-created research project. The institutional designation is fictional. There is no affiliation with the creators or rights holders of *Evangelion*.

## Abstract

Does dissolving every human boundary produce one living being? Under the model's fusion rule, dissolution is **necessary and insufficient** for a population of at least two. An entire population can return to LCL, retain indefinite viability and remain disconnected. A second counterexample connects every origin but leaves one without the reserves needed to live.

The principal theorem proves a conditional result for the revised SEELE procedure. It also identifies a conflict with a personal reading of the original goal. One integrated organism cannot preserve every original person as a separate embodied individual.

## Specification basis

* The [Production Proposal](https://wiki.evageeks.org/Resources:Neon_Genesis_Evangelion_Proposal_(Translation)) supplies the original objectives. The [page 13 scan](https://wiki.evageeks.org/images/d/da/Proposal_13_hip.jpg) specifies the fruit of the Tree of Life where the English text refers to the tree.
* The 1997 *Red Cross Book* supplies the later terminology and events. See [Patrick Yip's translation](https://wiki.evageeks.org/Red_Cross_Book), [Bochan_bird's theatrical program translation](https://www.evaotaku.com/html/rcb.html), the [glossary](https://www.evaotaku.com/html/rcb-glossary.html) and [episode 26′ notes](https://www.evaotaku.com/html/rcb-notes2.html). The notes distinguish SEELE's intended general death from Gendou's pursuit of reunion.

## Model and determination

Each original human remains an index for tracing contributions. Fields and physical form determine which potential fusion links can bind. A living single form requires one connected component covering all origins, each viable at assessment. A candidate link represents physical interdependence. Ordinary contact does not qualify. Memory access is modeled separately.

The protocol moves from a colony through field loss and an LCL intermediate to an assessed state. A plan may fail. For a ready scenario and an initial colony, the sufficient conditions are positive reserves everywhere and a designated root with a natural rank decreasing along some neighboring link at each other site. Strong induction then yields paths to the root.

| Lean result | Finding |
|---|---|
| [`human_instrumentality_project_verified`](HumanInstrumentalityProject/Verification/Correctness.lean) | A run exists under those conditions and every such run satisfies the structural assessment. |
| [`single_requires_dissolution`, `outcome_criterion`](HumanInstrumentalityProject/Verification/Connectivity.lean) | Every origin must be open. At the endpoint, positive stocks and connected candidate links are jointly necessary and sufficient. |
| [`deathless_iff`](HumanInstrumentalityProject/Verification/Correctness.lean) | Under the reserve law, perpetual viability requires positive initial stock and renewal at every origin. |
| [`individual_existence_can_be_restored`](HumanInstrumentalityProject/Verification/Correctness.lean) | An additional selective return operation restores living embodiment and breaks unity. |
| [`no_uniform_inverse`, `collective_with_distress`](HumanInstrumentalityProject/Verification/Countermodels.lean) | Prior maintenance settings can be lost. Complete access can coexist with reported loneliness and alienation. |

### Representative proof

A path between distinct sites has a first edge. Its origin must be unshielded and in LCL. Applying this argument at every site gives the following result, excerpted from [Connectivity.lean](HumanInstrumentalityProject/Verification/Connectivity.lean).

```lean
theorem single_requires_dissolution (many : Plural H) (h : SingleForm s) :
    Dissolved s ∧ Fluid s := by
  have op (a : H) : OpenAt s a := by
    obtain ⟨b, d⟩ := many.2 a
    exact path_requires_open d (h.2.2 a b)
  exact ⟨fun a => (op a).1, fun a => (op a).2⟩
```

## Reproduction

Install [Lean via elan](https://lean-lang.org/install/). From the repository root run

```sh
lake build
lake env lean Audit.lean
```

For the complete checks used by [GitHub Actions](.github/workflows/lean.yml), run `bash scripts/verify.sh` on Linux. The pinned Lean 4.19.0 distribution suffices. There are no external Lean packages. The local audit covers 41 core and 7 extension theorems, all with empty axiom dependency lists.

Import `HumanInstrumentalityProject` for the source-based core. The independent [information-theoretic extension](HumanInstrumentalityProject/Extensions/InformationTheory.lean) is noncanonical. It proves that instantaneous lossless exchange equalizes public transcripts while distinct agents can persist. Identity coincides if a single rule computes it entirely from those transcripts.

## Certification boundary

The nine core modeling choices include persistence of labels, a fusion rule, a reserve law and a hypothetical reconstitution operation. Two more choices apply only to the extension. The scientific creation of the fruit or tree, removal of original sin and curses, universal liberation, psychological relief, perfection and uninterrupted personal immortality remain unverified. Nothing in the proofs establishes physical realizability.

[Source analysis](docs/source-analysis.md) · [Traceability matrix](docs/requirements-traceability.md) · [Mathematical foundations](docs/mathematical-foundations.md) · [Assumptions](docs/assumptions.md) · [Verification report](docs/verification-report.md) · [Limitations](docs/limitations.md)

The [MIT license](LICENSE) applies only to original code and documentation. The cited texts, translations, characters and other third-party material remain the property of their respective rights holders.
