# Status

*As of 17 December 2026.*

This repository is a Haskell specification of the Spyderisk likelihood
calculator (V1.5): how a system model gives rise to a causal model, the algebra a likelihood lives in, and the algorithms that propagate one through the other.

Beside it is a pipeline that runs a domain model's generation rules either as SPARQL on a Fuseki server or in Haskell.

IT Innovation Centre, University of Southampton:

* Sándor Bartha: Haskell, pipeline scripts
* Betül Gokkaya: the example domain's base model and SPARQL generation rules
* Mike Surridge: research lead

## What is here

| Where | What |
|---|---|
| `modules/core/` | The library: the typed models, generation of the structural and causal models (with the population and arity of every created class and edge), the likelihood algebra and its implementations, and the inference algorithms. |
| `modules/turtle/` | Reading and writing models as Turtle, and deriving populations and arities for a causal model whichever engine wrote it. |
| `modules/loader/` | Loading a domain model written as Haskell tables. |
| `modules/testkit/` | The shared test harness and the Spaces example domain. |
| `apps/` | `spyderisk-run` (the calculator, on a bundled model or on a causal model read from Turtle), `spyderisk-generate` (the Haskell generation engine), `spyderisk-compare` (compares a domain in two formats, or two models), and `spyderisk-demo`, `spyderisk-examples` and `spyderisk-bench`. |
| `system_modeler/` | `pipeline.sh`, which takes a workspace from its tangible model through the structural and causal models to likelihoods; the example domain (`examples/domains/base_model_1.8/`); two example workspaces (`doors`, `offices`). |
| `notes/likelihood-calculator-overview/` | Slides: an overview of the likelihood calculator, its inputs, and the likelihood models and algorithms it supports. |
| `notes/two-rules-one-output/` | Slides, with SPARQL and Turtle files and a script to run them, showing that a threat class's population cannot be recovered from a rule's output, and that the same problem recurs for generated assets, causes and control strategies (an open problem). |
| `doc-src/` | The title page of the API documentation, and the scripts that build and check it. |

## What was checked on 17 December 2026

With GHC 9.10.3, cabal 3.12.1, Java 21 and Jena Fuseki 6.2.0:

* `make build` builds everything, and `make test` passes: 571 tests (531 in the
  specification suite, 36 for Turtle, 4 for the loader), and the checks on the
  direction of imports between layers.
* `make doc` builds the API documentation.
* `pipeline.sh all` runs to the end on both example workspaces, with each
  engine. The two engines give the same likelihood for every class of both
  workspaces.
* The README's command for a causal model read from outside runs on the
  `offices` workspace's files.
* `make demo` and `make examples` run.
* `spyderisk-run --efficient`: each of its seven calculations runs on the two
  largest bundled models (`small` and `populous`) in under 4 seconds and under
  100 MB of memory.
* In `notes/two-rules-one-output/`, both rules write the same 22 triples, as the slides say.

## Where it does not do what it says

* **The two engines' causal models are not identical.** Each reads the
  other's, and they agree on the likelihoods, but they name threat classes
  differently (for one, they list the roles in a different order), and in four rules
  (`S.C.SBSmE.3`, `S.D.nBPS.0`, `B.IS.BnUS.8`, `S.IS.BPSoB.8`) they label
  some roles differently: where a non-unique role is filled by a single class,
  the SPARQL rules label it `UniqueRole` and the Haskell engine
  `NonUniqueRole`. The calculator reads neither the names nor the labels.
* **A causal model alone does not determine its populations and arities.** Neither
  engine records everything that fixes what a generated class stands for (how its
  roles are joined, in particular), so the annotate step derives them by running the
  domain's Haskell rules, and needs those rules even for a model the SPARQL rules
  generated. `notes/two-rules-one-output/` explains the problem with an example.
* **The documentation is not complete.** `make doc-coverage` reports 166 of the 194 modules with every export documented.
* **The figures `spyderisk-run --help` gives for the `--efficient`
  calculations do not match a run today.** The sizes are bytes allocated, not memory in use, and the times are lower than measured (0.11 s listed for `ordinal-per-class`, 0.6 s measured).
* **Not checked:** `make bench`.
