# Spyderisk — a specification of the risk calculator

A Haskell specification of the Spyderisk likelihood calculator: the causal
model a system gives rise to, the algebra a likelihood lives in, and the
algorithms that propagate one through the other.

The code is laid out by module, and each module keeps its source and its tests
together:

```
modules/core/      src/ test/     the library and its specification suite
modules/turtle/    src/ test/     reads and writes models as Turtle
modules/loader/    src/ test/     reads a domain written as Haskell tables
modules/testkit/   src/           the test harness and the Spaces example, shared
apps/                             the executables
system_modeler/                   the pipeline, run as steps or as a whole
notes/                            slides, and the files of the examples they present
doc-src/                          the title page and the documentation tooling
```

Where the work stands is recorded in [STATUS.md](STATUS.md), and who did it in
[CONTRIBUTORS.md](CONTRIBUTORS.md).

The core's tests are also the worked examples. Source and tests are documented
together, so each law names the test that checks it, and the name links to that
test.

## Requirements

* GHC 9.10 and cabal 3.12: for the build, and for every pipeline step.
* A network connection to Hackage for the first build. Beyond the packages that
  come with GHC, the code depends on three: `prettyprinter` (the core library),
  `rdf4h` (the Turtle reader in `modules/turtle/`) and `hint` (`modules/loader/`,
  which compiles a domain's Haskell tables when it loads them). With what they
  depend on in turn, mostly `rdf4h`'s, the first build downloads about 120
  packages.
* Python 3, with its standard library: for every pipeline step.
* For the pipeline's `fuseki` engine, and for the example in
  `notes/two-rules-one-output/`:
  * Java 21, and `curl`;
  * a network connection on the first run, which creates a Python environment
    in `system_modeler/tools/.venv` and downloads Apache Jena Fuseki into
    `system_modeler/tools/fuseki/`;
  * port 3030 free: Fuseki runs there while a pipeline command runs.
* LaTeX, with `latexmk`: for the slides in `notes/`.

## Building

After cloning, run `cabal update` once, so that cabal knows the packages on
Hackage, and then:

```
make build        # the library and the executables
make test         # the specification suite, and the layering checks
make doc          # API documentation into doc/
make doc-coverage # which modules are still under-documented
make demo         # the case studies, through the calculator
make examples     # worked examples: one model through several carriers
make bench        # where each carrier stops being usable, and its cost
```

The suite carries its own test harness.

## Running a calculation

```
cabal run spyderisk-run -- --help
```

names every model, likelihood implementation, algorithm and policy the
library reaches, including the combinations that cannot finish.
`--efficient NAME` runs one of a few whole calculations known to finish on the
largest bundled models within 8 GB and 10 seconds; name the model with
`--model small` or `--model populous`, since without it the run is on the
smallest one, `bare`.

## Running the calculator on a generated model

```
cabal run spyderisk-run -- --read-causal causal_model.ttl \
    --read-domain structural_domain_model.ttl \
    --read-domain causal_domain_model.ttl \
    --read-priors priors.txt \
    --read-annotations causal_annotations.txt \
    --impl ordinal --algorithm kleene
```

| Parameter | Meaning |
|---|---|
| `--read-causal` | the causal model, as Turtle: its classes, causal edges, whether each class is a singleton, and which classes are correlated |
| `--read-domain` | the domain model the causal model is typed over: one file, or one per part (structural, causal) |
| `--read-priors` | the likelihoods of the exogenous classes. The file states its likelihood type (`scale likelihood ordinal5`), which must be compatible with the `--impl` parameter |
| `--read-annotations` | optional: the population of each class and the arity of each edge. Without it, a class has only its singleton bit and an edge its default arity |
| `--impl` | the likelihood implementation |
| `--algorithm` | the inference algorithm |

`cabal run spyderisk-run -- --help` lists the implementations and algorithms.

## Running the pipeline

`system_modeler/pipeline.sh` takes a workspace from its tangible model to
likelihoods. A workspace is a folder with `tangible_model.ttl`,
`populations.txt`, `priors.txt` and `workspace.txt` (the link to its domain
folder); every step writes into its `generated/`.

| Step | Reads | Writes |
|---|---|---|
| `init WORKSPACE --domain DIR` | the domain folder | `workspace.txt` |
| `structural WORKSPACE` | `tangible_model.ttl` | `generated/structural_model.ttl` |
| `causal WORKSPACE` | `generated/structural_model.ttl` | `generated/causal_model.ttl` |
| `annotate WORKSPACE` | `generated/structural_model.ttl`, `generated/causal_model.ttl`, `populations.txt` | `generated/causal_annotations.txt` |
| `likelihood WORKSPACE` | `generated/causal_model.ttl`, `generated/causal_annotations.txt`, `priors.txt` | `generated/result.txt` |
| `all WORKSPACE` | as above | the four steps after `init`, in order |

| Option | Meaning | Default |
|---|---|---|
| `--engine` | `fuseki` runs the domain's SPARQL rules on a Fuseki server; `haskell` runs the domain's Haskell tables | `fuseki` |
| `--populations F` | the populations file: a count for an asset class, an arity for a relation. A class it does not name is read as its singleton bit, and a class that is not a singleton must be named; a file with only its first line, `spyderisk-populations 1`, names nothing | `populations.txt` |
| `--priors F` | the priors file | `priors.txt` |
| `--result F` | where the likelihoods go | `generated/result.txt` |
| `--impl`, `--algorithm` | as for `spyderisk-run` | `ordinal`, `kleene` |

The annotations follow the populations file: `NAME.txt` other than
`populations.txt` gives `generated/causal_annotations.NAME.txt`.

```
system_modeler/pipeline.sh all system_modeler/examples/workspaces/offices --engine haskell
system_modeler/pipeline.sh all system_modeler/examples/workspaces/offices
```

See [Requirements](#requirements) for what each engine needs.

## The notes

Each folder under `notes/` holds a set of slides, in LaTeX (`latexmk -pdf`
builds them), and the files of any example they present.

* `notes/likelihood-calculator-overview/`: what the likelihood calculator is,
  what it takes in, and which likelihood models and algorithms it supports.
* `notes/two-rules-one-output/`: why a threat class's population cannot be
  recovered from a generation rule's output, and the open problem behind it.
  `run.sh` runs the example's two SPARQL rules and prints what each writes; it
  uses the Fuseki that the pipeline installs.

## Where to start reading

`make doc` and then `doc/index.html`: the title page is a map of every module,
grouped by what it is for.

## Licence

Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
