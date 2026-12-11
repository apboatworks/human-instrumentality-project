# Mathematical foundations

## State and identity

The type `H` indexes the original population, including contributions after loss of individual form. `Plural H` supplies an inhabitant and, for every origin, a distinct other. No finiteness or decidable equality is required. A state assigns each origin two retained labels, field status and physical form. Its plan supplies potential fusion seams, metabolic parameters, access and affect reports.

For a fixed state let an open site have no field and be in LCL. Two open sites are bonded if a seam is proposed in either direction. `Path` has a zero-length constructor and an edge-prepending constructor. Reversal and concatenation prove that reachability by bonds is an equivalence relation. Consequently one can reason about organisms as equivalence classes without constructing quotient values.

`SingleForm` requires a nonempty population, positive viability for each contribution now and a path between every pair. This excludes extinction and disconnected survivors. `Individual` requires embodiment and isolation from distinct indices. The bond rule makes the latter automatic for bodies (`individual_iff_body`). The barrier independently suffices for isolation even in fluid. Conversely, an isolated fluid site need not be embodied.

## Protocol

| Phase | Rule | Observation |
|---|---|---|
| colony | Require `Ready` and `Initial` for initiation | Plural, embodied, field-bearing, individually viable, private memory access |
| impact | `antiAT` clears all fields | Body data persist at this abstraction boundary |
| sea | `gaf` converts all forms to LCL and discards candidate seams | Every site is open and isolated |
| assessed | `integrate` installs a supplied plan | Check `SingleForm` or its negation `Failure` |
| optional return | Outside `Run`, apply `restore` with a selection function | Selected sites regain form and isolation |

`Step` is indexed by source and destination phase. `Run` composes exactly three steps. Only the first step is guarded. `run_iff` characterizes all such runs by their guards and the functional endpoint. Failure is an allowed assessment. No fairness, eventual initiation or guarantee of a favorable plan is postulated.

## Why the local certificate works

A routing certificate assigns a natural rank to each site and a designated root. A nonroot needs some neighbor with strictly smaller rank. Strong induction constructs a finite path to the root even on an infinite population. Reverse the second path and append it to the first to connect any pair. At the assessed endpoint all sites are open, so every proposed adjacency yields a bond. Positive stocks supply the separate viability obligation.

In the converse direction, inspect the first edge of a path to any distinct site. It requires the origin to be open. Plurality therefore forces universal field loss and LCL for *any* single form under the bond rule, including states outside the protocol. In the one-site case a zero-length path suffices and the argument would fail. Necessity depends on I04. The independent endpoint criterion `outcome_criterion` works even without a supplied rank.

## Survival and partial recovery

For stock $s$ and renewal bit $b$ define $f(0)=s$ and $f(n+1)=\max(0,f(n)+b-1)$. Induction gives $f(n)=s$ with renewal and $f(n)=\max(0,s-n)$ without. In the latter case $n=s$ witnesses exhaustion. Thus perpetual viability holds exactly when every site has positive stock and renewal. The projection changes reserves only. It makes no statement about what happens during impact.

An individual return breaks universal reachability because there is another origin. Retaining labels does not restore every old parameter. In particular two initial populations differing in renewal policy reach definitionally equal outcomes under the same plan. A left inverse on all initial states would equate the two Boolean policies.

## Separate communication experiment

A receiver observes optional symbols from each sender. A lossless link delivers the symbol from tick $n$ at tick $n+d$. Equal output histories then imply pointwise equal input histories. Nevertheless, a one-tick buffer exposes no current symbol at tick zero. With zero latency every receiver knows each current symbol. Induction on a common finite query list proves equal transcripts. A shared classifier of transcripts must assign equal identities. The broadcast model instead keeps an origin bit alongside the transcript, yielding two distinct agents despite perfect exchange. This is a zero-error result without a Shannon entropy calculation.
