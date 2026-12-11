# Requirements traceability

Scope is every identified project objective, constraint used, and verification question, excluding unrelated plot and production details. See [source analysis](source-analysis.md) for editions. P numbers are proposal pages, G entries are pamphlet glossary headings, N numbers are pamphlet episode notes. E means explicit statement (including statements of intent), U unresolved interpretation, I interpretive choice, D derived test. A model can represent a stated aim without establishing its attainment.

| ID | Source | Meaning | Class | Formal treatment | Disposition |
|---|---|---|---|---|---|
| P01 | P2, 6, 13 | Artificial evolution in response to an impasse | E | Initial to integrated population | Structural proxy only |
| P02 | P13 | Liberate all humanity | E | Quantify over every original index | Scope modeled, liberation open |
| P03 | P13 translation | Scientifically recreate the Tree | E | Compare with TreeOfLife | Scientific equivalence open |
| P04 | P13 scan, N26 Fruits | Produce the fruit of the Tree, versus combine fruits | U | Distinguish production, combination and consumption | Production and delivery open |
| P05 | P13 | Remove death | E | Deathless and PersonalSurvival | Conditional for contributions, incompatible with R07 for separate persons |
| P06 | P13 | Release from original sin | E | No observable discharge rule | Open |
| P07 | P13 | Release from curses | E | No domain of curses or intervention | Open |
| P08 | P13, P2 | Perfect human and ultimate evolution | E | No order of evolutionary value | Open |
| P09 | P13 heading | Rescue from despair | U | No specified mental criterion | Open |
| P10 | P22 | Equality and utopia are Gendo’s expectations | E | No distributive criterion | Outside contract |
| P11 | P28 | Proposed cancellation | E | No inevitability claim | Separate continuity |
| R01 | Commentary, G Angels, Adam | Last opponent gone, humanity also classed as Angel | E | Angel, Ready | Modeled |
| R02 | G Lilith, Eva-01, SEELE, N26 | Loss during planning, revised medium, subsequent return | E | Scenario, selectedMedium | Checked by `ready_selects_eva01` under Ready |
| R03 | G Fruits, Tree of Life, N26 Fruits | Human wisdom and Angel life joined, inverted Tree appears | E | endowment, TreeOfLife | Emblem only, `ready_yields_tree` |
| R04 | G Third Impact, Instrumentality Project, N25–26 | SEELE induces crisis, individual forms shed | E | Staged run | Conditional, `run_iff` |
| R05 | G A.T. Field, N26 Fruits | Field separates people and supports form | E | Field blocks incident bonds | `field_isolates` proved, body maintenance stipulated initially |
| R06 | G Chamber of Gaf, L.C.L, N26 Fruits | Return to common fluid | E | LCL intermediate | `sea_before_assembly` proved |
| R07 | G Community, Single Being, Instrumentality Project | One living individual in place of a colony | E | SingleForm | Conditional, `outcome_criterion` and `assess_run` |
| R08 | G Yui, Rei, Dummy Plug | Soul, personality and embodiment differ | E | Separate data, no identity inference | Modeled |
| R09 | N25–26, G Gendou | Death intended, competing aim of recovering Yui | E | Compare strict survival with R07 | `single_excludes_personal_survival`, Gendou excluded |
| R10 | N26 Door, interview | Loneliness, avoidance and interpersonal pain | U | Independent affect under identical mechanics | `collective_with_distress`, `calm_counterpart` refute entailment of cure |
| R11 | N26 final passage, G Rei | Decision matters, no guaranteed outcome | E | Possible runs only | No inevitability |
| I01 | R07–08, P02 | Fixed cohort, at least two distinct origins, persistent soul and memory labels | I | Plural, state invariants | `colony_initial`, `step_preserves_traces` |
| I02 | R01–04 | Restrict to revised route, coarse order and atomic updates | I | Ready, Step | `run_iff`, `scenario_ready` |
| I03 | R05–06 | Binary ego boundaries, global anti-field operation | I | Neutralization then Gaf | By update, `anti_at_field_dissolves_boundaries` |
| I04 | R05–07 | Obligatory fusion links between unshielded fluid contributions define organism components | I | Bond and finite paths | `bond_equivalence`, `individual_iff_body` |
| I05 | R07 | Local descent to common root suffices for global integration | I | Rank certificate | `Routing.connected` proved for supplied certificate |
| I06 | R07, P05 | Viability by finite reserves with optional replenishment | I | Fuel over time | `sustained`, `depletion` proved |
| I07 | P05, R09 | Compare perpetual contribution with continued separate embodiment | I | Two survival tests | `deathless_iff`, `divergent_futures` |
| I08 | R08, R10 | Independent conscious access and affect reports | I | Collective, distress | `single_without_collective` and R10 witnesses |
| I09 | R08, R11 | Optional selective restoration from retained traces | I | Reconstitution | Conditional, `individual_existence_can_be_restored` |
| D01 | R07 | Are dissolved boundaries necessary or sufficient? | D | Isolation proof and failed runs | Necessary for plural cohort, insufficient by `dissolution_insufficient` |
| D02 | P05 | Does dissolution guarantee or require survival? | D | Contrasting schedules | Neither across states for Deathless, `divergent_futures` and `deathless_without_dissolution` |
| D03 | R08, I09 | Is recovery an inverse? | D | Collision of histories | Refuted in general, `no_uniform_inverse` |
| X01 | Independent inquiry | Perfect exchange versus identity | I | Separate channel model | `perfect_with_distinct_agents` refutes general collapse |
| X02 | Independent inquiry | Identity computed solely from a common finite query list and its answers | I | Shared classifier | Collapse proved by `transcript_identity_collapse` |
| D04 | R01–07, I01–07 | Existence and universal assessment of the specified run | D | Local rank and positive reserves | `human_instrumentality_project_verified` proved |
