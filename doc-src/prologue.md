= Spyderisk

A Haskell specification of Spyderisk's likelihood calculator: from the
domain and tangible models up to likelihoods.

The code is two halves that meet at one data structure.
The __modelling half__ is graph machinery — typed graphs, subtyping, and
rewriting — that expands a tangible model into a causal model and its
grounding.
The __inference half__ is the likelihood calculator: it computes a value for
every class of that causal model.

== The pipeline

@
  TANGIBLE MODEL   +   ARITIES         +   GROUNDING
    "Spyderisk.Model.System"      "Spyderisk.Model.Arity"       "Spyderisk.Likelihood.Input.Grounding"
    instances and their           which wiring each          a population per asset,
    relations                     relation has              asserted by the modeller
        |
        |  structural rules, to fixpoint      "Spyderisk.Model.Generate"
        |
        | <-- domain: asset types, subtypes, rules   "Spyderisk.Model.Domain"
        v
  STRUCTURAL MODEL   +   GROUNDING
    classes and relations         plus a population per created asset
        |
        |  causal rules, to their closure     "Spyderisk.Model.Generate"
        v
  CAUSAL MODEL   +   GROUNDING
    causedBy, induces,            plus a population per causal class
    hasControl, triggeredBy       and an arity per causal edge
        |
  ================= THE LIKELIHOOD CALCULATOR ===================
        |
        |  translation        "Spyderisk.Infer.Solver.Translate"
        v
  LIFTED CAUSAL NETWORK                     "Spyderisk.Infer.Solver.Network"
    one node per class, carrying its population and either a prior or a
    gate; an arity and a polarity on every edge; cycles permitted
        |
        | <-- AN API IMPLEMENTATION   "Spyderisk.Likelihood.API"
        |     `LikelihoodCalculationModel` — the algebra, the error it claims,
        |     and the model boundary.  Shipped: Spyderisk.Likelihood.Impl.*
        |
        |  SOLVERS                    "Spyderisk.Infer.Solver.Solve"
        |
        v
  A LIKELIHOOD PER CLASS
  ===============================================================
@

The calculator's boundary is the lifted causal network (Spyderisk.Infer.Solver.Network") 
and an API ()"Spyderisk.Likelihood.API"). Solvers in the calculator only refers to these two.

@Spyderisk.Likelihood.Impl.*@ is a set of implementations of that API.

== Layers

Four Spyderisk layers over a mathematical foundation, with a one-way import
direction that @doc-src\/check-layers.sh@ enforces and @make test@ runs:

@
  Math.*                  general mathematics; no Spyderisk in it
  Spyderisk.Vocab.*       what a model may say; Model and Infer both read it
  Spyderisk.Model.*       modelling: a tangible model in, a causal model out
  Spyderisk.Likelihood.*  THE PARAMETER: what a likelihood is, and how it
                          combines.  .API is all a solver sees of it;
                          .Impl holds the implementations shipped here
  Spyderisk.Infer.*       the solvers, written over Likelihood.API
@

The likelihood model is a __parameter__ of the inference layer rather than a
part of it, which is why it is a sibling namespace and not a child one.  Two
arrows carry the partition: @Spyderisk.Infer.*@ reads @Spyderisk.Likelihood.API@
and never @Spyderisk.Likelihood.Impl.*@, so no algorithm knows which
implementation it is running; and nothing under @Spyderisk.Likelihood.*@ reads
@Spyderisk.Model.*@ or @Spyderisk.Infer.*@, because a parameter does not depend
on what it parameterises.

=== Mathematics — @Math.*@

General-purpose mathematics with no Spyderisk in it.  Nothing here imports
anything from @Spyderisk.*@, and @doc-src\/check-layers.sh@ enforces that.

* "Math.Category" — a category as a typeclass, and the commuting-diagram check
  that every typing triangle is stated with.
* "Math.Preorder" — a preorder stored as its reflexive-transitive closure.
* "Math.FinMap" — finite maps that may carry inverse information.
* "Math.Set" — a finite set, as a thin newtype over @Data.Set@ naming exactly
  the operations a `Math.ValuationAlgebra.Domain` needs and no more.  Every
  operation is a /set/ operation, independent of the order the elements happen
  to be stored in; the one function that produces an order says so in its name.
  "Math.ValuationAlgebra" restates these under the @dom*@ vocabulary the
  solvers are written in.
* "Math.Quiver", "Math.Quiver.Internal" — directed multigraphs and their
  homomorphisms.
* "Math.PQuiver" — quivers preordered on /both/ nodes and arrows, with lax
  homomorphisms; this is where subtyping lives.
* "Math.Slice" — the slice category, which is what "typed over" means.
* "Math.Rewrite" — rule application and fixpoint control flow, with matching
  and pushouts supplied as callbacks.
* "Math.Semiring" — a commutative semiring, and the idempotence that unlocks a
  fixpoint.
* "Math.Residuated" — an ordered commutative monoid with a residual: what a
  count scale and an ordinal scale have in common.
* "Math.ValuationAlgebra" — combination and projection, five laws.  The
  interface every solver reads.  `SemiringValuationAlgebra` adds the fibrewise
  sum and the neutral and null elements, the latter built from an ambient
  `Env` — the frame assignment a valuation algebra's setup carries, so that
  the fibres stay indexed by __domains__.  With them the structure is a
  /semiring induced valuation algebra/: a functor from the lattice of domains
  into commutative semirings.  `LaxValuationAlgebra` states V1–V5 up to a
  tolerance, and `Exact` places the strict case at `vEps = 0` under the
  discrete metric.
* "Math.Metric" — a distance, satisfying the triangle inequality, in which an
  approximate law composes along a propagation.
* "Math.Lattice" — the order an iterative fixpoint needs.  It orders /within/
  a fibre, where combination moves /between/ fibres.  Two operations and no
  least element, a bottom being built at a frame.
* "Math.LocalComputation.Frame" — a domain with each variable's number of
  states, and the assignment arithmetic over it.  What the table-shaped
  carriers share.
* "Math.LocalComputation.Policy" — the dials, as data: an elimination order
  and the join tree it induces, a condensation, a width, a budget.  All graph
  operations over domains.
* "Math.LocalComputation.Algorithm" — which algorithm accepts which policy, as
  an associated type.  A width appears in exactly one algorithm's policy, the
  approximate one; handing the wrong decomposition to a solver is a type
  error.
* "Math.LocalComputation.Algorithm.Condense" — strongly connected components,
  in topological order.  Needs no algebra.
* "Math.LocalComputation.Algorithm.JunctionTree" — Shenoy–Shafer propagation
  over the acyclic skeleton: two passes give every variable's marginal, and
  the recursion is well founded because the decomposition is a tree.
* "Math.LocalComputation.Algorithm.Hugin" — the same two passes over the same
  tree, reached by dividing a separator back out instead of recomputing a
  product per neighbour.  Leaves every clique holding its own marginal, and
  is the one algorithm that asks a carrier for more than the algebra.
* "Math.LocalComputation.Algorithm.Lazy" — the junction tree's schedule and
  answer with each bag's potential left as the /set/ of factors assigned to
  it, so a bag of width @w@ need never hold @|Ω_w|@ cells.  Asks the carrier
  for nothing beyond the algebra.
* "Math.LocalComputation.Algorithm.Idempotent" — HUGIN's mirror: the same
  in-place propagation with the division dropped, which absorption makes safe.
  Runs over the carriers HUGIN refuses, and refuses the one it accepts.
* "Math.LocalComputation.Algorithm.JoinGraph" — the same propagation over a
  join /graph/, swept a fixed number of rounds.  Bounds the clusters where
  the junction tree pays the model's treewidth, and interpolates: at an
  i-bound above that treewidth the graph is a tree and the answer is exact.
* "Math.LocalComputation.Algorithm.Kleene" — a cycle resolved by iteration to
  a least fixpoint, over factors or over plain values.
* "Math.LocalComputation.Algorithm.Eliminate" — variable elimination, exact
  and width-bounded.  The second exact solver; its mini-bucket variant puts
  the approximation in the /schedule/, leaving the carrier exact.
* "Math.LocalComputation.Divisible" — @⊘@, the optional extra that unlocks
  HUGIN.  The mirror of idempotence: an idempotent @⊗@ collapses a repeated
  factor and leaves nothing to divide out, so no carrier here has both.
* "Math.LocalComputation.Idempotence" — @f ⊗ f↓x = f@, the optional extra that
  unlocks the idempotent architecture.  Division's complement: between them
  the two classes cut the carriers in half and leave none without an in-place
  propagation.
* "Math.LocalComputation.Approx" — approximation by an inclusion/retraction
  pair: the one datum a family that is not closed under the operations needs.
* "Math.LocalComputation.Carrier.Table" — exact, one semiring value per
  assignment.
* "Math.LocalComputation.Carrier.Factored" — a product of tables no wider than
  @w@.
* "Math.LocalComputation.Carrier.Hybrid" — exact below a width bound,
  retracted above.
* "Math.LocalComputation.Copula" — the Gaussian-copula completion: margins and
  pairwise correlations to a joint.  The inter-class /site/ of a summary,
  independent of what the margins mean.
* "Math.Gaussian" — the normal CDF and its inverse, Cholesky, Gauss–Legendre
  nodes, and Genz's transformation of a multivariate-normal rectangle
  probability.
* "Math.Semiring.Prob" — \(( \mathbb{R}_{\geq 0}, +, \times )\).
* "Math.Semiring.Bool" — \(( \{0,1\}, \vee, \wedge )\).
* "Math.PQuiver.Rewrite" — subtype-aware match enumeration.
* "Math.TypedGraph", "Math.TypedGraph.Rewrite", "Math.TypedGraph.Fresh" — the
  concrete typed-graph instance of all of the above, identifier allocation for
  the elements a pushout adds, and the record of what fired where that lets a
  caller read a rule's own role bindings instead of reconstructing them.
* "Math.TypedGraph.Union" — gluing two typed graphs together, with an
  embedding of each part into the result: @union@ for the gluing, @widen@ for
  moving a graph typed over a part to be typed over the whole. Generic over
  what the two parts and their connecting elements mean; "Spyderisk.Model.Core"
  is where a Spyderisk schema is built from it.
* "Math.Graph" — a second directed multigraph: opaque ids and ordered
  adjacency, for traversal rather than for rewriting.
* "Math.Isomorphism" — whether two labelled directed multigraphs are the same up
  to renaming: colour refinement, then a search that breaks what refinement
  cannot, with the bijection checked before it is returned.
* "Math.Quiver.Pretty", "Math.PQuiver.Pretty", "Math.TypedGraph.Pretty" —
  rendering.

=== Spyderisk vocabulary — @Spyderisk.Vocab.*@

What a Spyderisk model may say.  Every other layer is written over this, and
nothing here imports any of them.  Two modules, and the test of whether a
third belongs is whether the __modelling__ layer needs it: both of these are
read by "Spyderisk.Model.Generate" when it derives what a firing permits, and
that is why they are not behind the likelihood model's interface.

* "Spyderisk.Vocab.Cardinality" — the arity of a relation: a cardinality at
  each endpoint.  'Spyderisk.Vocab.Cardinality.Cardinality' is itself the
  coarsest population scale, which is the scale the arity derivation runs at.
* "Spyderisk.Vocab.Population" — the population arithmetic, as an interface:
  how much a class stands for, and how much of a parent class one child
  instance sees.  The concrete scales that satisfy it are implementations and
  live under @Spyderisk.Likelihood.Impl.*@; what is shared is the interface
  and the arithmetic written against it.

=== Modelling — @Spyderisk.Model.*@

A tangible model in, a causal model out — the calculator's input.  Imports
nothing from @Spyderisk.Infer.*@.

* "Spyderisk.Model.Sort" — which of the four graphs an identifier names an
  element of: @Core@, @Domain@, @System@ or @Pattern@.  Every signature below
  that carries a node or edge identifier says which.
* "Spyderisk.Model.Core" — the core model: the graph every other level is
  ultimately typed over.
* "Spyderisk.Model.Domain" — asset types, causal subtypes, and the annotations
  that sit beside the domain graph.
* "Spyderisk.Model.System" — instance graphs typed over a domain; tangible,
  structural, and causal models are all this one type.

* "Spyderisk.Model.Arity" — which wirings a model has: an arity asserted
  per system relation class, and one derived per causal edge.  A wiring, read
  at cardinality and so independent of the populations.
* "Spyderisk.Model.Generate" — applying the domain's rules, structural and
  causal, and recording at each firing /how/ every class it creates is to be
  counted, as a recipe, together with the arity of every edge it adds.  The
  recipe names roles and arities and no population, which is what lets
  generation be monomorphic while grounding is not.
* "Spyderisk.Model.Pretty" — rendering typed over a domain.
* "Spyderisk.Model.Compare" — a model as a graph of its classes' types and its
  edges' kinds, so that two models made apart can be compared for isomorphism.

=== Stating the values — @Spyderisk.Likelihood.Input.*@

How a user says what a model's likelihoods and populations are, at whatever
implementation was chosen.  Keyed by model class, so this is the one part of
@Spyderisk.Likelihood.*@ that reads @Spyderisk.Model.*@.

* "Spyderisk.Likelihood.Input.Priors" — what a modeller asserts about an
  exogenous class, and the plumbing that carries one statement per domain type
  to every instance of it.  There is no common stated vocabulary: every
  likelihood type has its own input method, and so does every population type,
  so an implementation reading an ordinal level is given a level rather than a
  probability rounded to one.
* "Spyderisk.Likelihood.Input.Grounding" — how many instances each class stands
  for: a population per class, the fan-out and fan-in that follow from a
  population and the relation's arity, and the evaluation of the recipes
  "Spyderisk.Model.Generate" recorded, at whatever population type the caller
  reads the model through.
* "Spyderisk.Likelihood.Input.Correlation" — whether an exogenous class's own
  population acts together or apart: the two-valued annotation
  "Spyderisk.Infer.Solver.Translate" reads to decide whether a class stays a
  bare prior or is redirected through a synthetic singleton parent.

=== The likelihood model, as an interface — @Spyderisk.Likelihood.API@

What a solver sees of the parameter, and all that it sees.

* "Spyderisk.Likelihood.API" — __the interface, collected__.  `LikelihoodCalculationModel` is
  the conjunction of three obligations — the algebra, the error the carrier
  claims, and the model boundary — as a constraint synonym.  Each solver
  carries the constraint set it needs.
* "Spyderisk.Likelihood.API.LikelihoodCalculationModelSemantics" — the interface for the model boundary: it
  specifies how to turn the model's concepts into the abstract mathematical
  ones the solver needs.
* "Spyderisk.Likelihood.API.Gate" — what a causal edge means: combinator,
  quantifier, polarity, arity.  The language a local problem is handed over in,
  written by the lift and read by an implementation, so it belongs to neither
  side.
* "Spyderisk.Likelihood.API.GateEval" — the second way an implementation may
  present itself: the model as an /evaluator/ rather than as factors, the
  parents' values in and the child's value out.  A width-1 representation with
  no frame, driven to a least fixpoint by "Math.LocalComputation.Algorithm.Kleene".
* "Spyderisk.Likelihood.API.Tabular" — `TabularModel`, the optional pointwise
  construction path: give the model one cell at a time over a finite state
  space and the table-shaped carriers are filled in.  An interface, not an
  obligation — a representation whose content is a joint rather than a grid
  implements the boundary directly.

=== Carriers — @Spyderisk.Likelihood.Impl.Carrier.*@

Where a model enters each representation.  The first four are one orphan
instance apiece over a carrier defined in @Math.*@; the last three are
carriers in their own right, their definitions consuming the model boundary —
a rate summarises a population of exchangeable instances.


* "Spyderisk.Likelihood.Impl.Carrier.Table" — the boundary for the exact carrier.
* "Spyderisk.Likelihood.Impl.Carrier.Factored" — the boundary for the factored carrier.
* "Spyderisk.Likelihood.Impl.Carrier.Hybrid" — the boundary for the hybrid carrier.
* "Spyderisk.Likelihood.Impl.Carrier.Approx" — the boundary for any carrier defined by
  a retraction.
* "Spyderisk.Likelihood.Impl.Carrier.Rates" — one number per class: include is a
  binomial, retract is the mean rate.
* "Spyderisk.Likelihood.Impl.Carrier.Pairwise" — rates and pairwise correlations.
* "Spyderisk.Likelihood.Impl.Carrier.Beta" — a beta-binomial margin per class and a
  Gaussian copula across them.  Two reals per class __whatever the population
  is__, so it is the one carrier here that scales in \(N\); the only one that
  satisfies L1; and the one with the largest schedule-invariance tolerance.
* "Spyderisk.Likelihood.Impl.Carrier.TripleFac" — "Spyderisk.Likelihood.Impl.Value.Triple"
  given a domain, so the generic Kleene solver can drive it in place of the
  bespoke sweep it was propagated by before.  Defined for the one shape that
  schedule builds, and refusing the rest.
* "Spyderisk.Likelihood.Impl.Carrier.PerClass" — one value per class, and the gates
  not yet applied to them: the bookkeeping that makes @combine@ and
  @marginalise@ __total__ for a carrier of that shape.  @combine@ merges and
  applies nothing, @marginalise@ applies every gate it can, so every
  marginal is a product of independent per-class values.
* "Spyderisk.Likelihood.Impl.Carrier.TripleTot" — the triple on that carrier: the
  Java's gate evaluator, total, and agreeing with
  "Spyderisk.Likelihood.Impl.Carrier.TripleFac" wherever that is defined.
* "Spyderisk.Likelihood.Impl.Carrier.LevelFac" — one __level__ per class, with
  \"all fire\" and \"any fire\" recomputed at each edge's own effective
  population rather than summarised once per class.  Exact against
  @Tab (Lvl v)@ at \(O(1)\) per class, and the one carrier here whose
  retraction is named as an @Approximates@ instance rather than only claimed.

=== Values — @Spyderisk.Likelihood.Impl.Value.*@

The concrete algebras a carrier is built over.

* "Spyderisk.Likelihood.Impl.Value.Ordinal" — the two five-point ordinal scales
  the ordinal implementations below are built on, and the population arithmetic
  over them.  Free of any algebra: what a carrier does with the scale is the
  carrier's own.
* "Spyderisk.Likelihood.Impl.Value.SemiProb" — \(( \mathbb{R}_{\geq 0}, +, \times )\),
  with exact population semantics.
* "Spyderisk.Likelihood.Impl.Value.Triple" — three levels per class — typical, all
  of them, at least one — carried as a __value__, with no frame and no factor.
  The Java Spyderisk's algorithm, and the cheapest solver here.
* "Spyderisk.Likelihood.Impl.Value.Conc" — mean and concentration, 25 states: a
  coarsening of the multiset frame that does not grow with the population, and
  still a lawful frame.
* "Spyderisk.Likelihood.Impl.Value.Multiset" — a class's state is the whole
  multiset of its instances' levels, so an ordinal population is represented
  exactly.  @C(N+4,4)@ states, so an oracle at small @N@, and the reference the
  spread models are measured against.
* "Spyderisk.Likelihood.Impl.Value.LevelFrame" — the ordinal scale carried in the
  frame, so that every factor is an indicator.
* "Spyderisk.Likelihood.Impl.Value.SemiBool" — \(( \{0,1\}, \vee, \wedge )\), which
  turns the solver into a constraint solver.
* "Spyderisk.Likelihood.Impl.Value.SemiOrdinal" — the ordinal scale as the semiring
  \((\mathrm{Olik}, \max, \min)\), the possibility reading.  Sound in the
  belief route, and where @gateGrade@ is defined.

=== Inference — @Spyderisk.Infer.*@

What the general algorithms above are pointed at.

* "Spyderisk.Infer.Solver.Network" — the lifted causal network, and the structural
  layer over it: ancestry, parent order, d-separation.  Everything true of the
  causal model's graph alone.
* "Spyderisk.Infer.Solver.Unroll" — a cycle resolved by unrolling, needing no
  algebra at all.  Spyderisk-specific because it rebuilds gates.
* "Spyderisk.Infer.Solver.Polarity" — where the negation is, and how much of it can
  be removed: the monotonicity and mixed-polarity guards, and the exact
  transformation that turns a negated exogenous parent into an inverted prior.
* "Spyderisk.Infer.Solver.Enumerate" — every assignment, weighted and summed.
  The one solver here with __no carrier at all__: it reads the model's own
  rows and multiplies scalars.  An oracle, exponential by construction.
* "Spyderisk.Infer.Solver.Solve" — the composite: every cycle unrolled to its
  least fixpoint, and the resulting DAG propagated by a DAG solver.

=== The catalogue — @Spyderisk.Catalogue@

An implementation paired with an algorithm is neither of the two, so it lives
above both.  This is the one module that imports @Spyderisk.Infer@ and
@Spyderisk.Likelihood.Impl.*@ together, and __nothing imports it__ — which is
what makes that safe.

* "Spyderisk.Catalogue" — the calculations this library ships, by name: the
  carriers paired with the algorithm each is run under, the implementations a
  caller may choose between, and the pairings worth naming with what each was
  measured to cost.  A menu rather than a dispatcher: a carrier is a type, so a
  caller choosing from a string writes the @case@ and gets an unrunnable
  pairing rejected by the compiler.

=== What crosses the boundary — @Spyderisk.Exchange.*@

What the calculator is handed from outside, and what it hands back.  A boundary
has to name both sides of itself — the modelling layer, the input methods and
what a run takes — so, like the catalogue, this is a namespace that names them
all and that __nothing imports__.

* "Spyderisk.Exchange.Syntax" — the line grammar of the priors and result
  files, and nothing about what a line means: a keyword, whitespace-separated
  fields, @#@ to end of line, and no escapes.  Plain enough that the program on
  the other side of the boundary can emit it without a parser library, which is
  the point of it.
* "Spyderisk.Exchange.Model" — a domain graph and a causal model built from
  declarations, and the declarations read back off one.  The domain half is
  there because the lift reads it: mostly for typing, but once — the
  @undermines@ relation — for a fact about the vocabulary that appears in no
  system model and decides where a synthetic OR node goes.
* "Spyderisk.Exchange.Scale" — what a value in a file means.  A file names the
  scale its numbers are written on, and never the carrier that will read them;
  a file at another scale than a run asks for is __refused, never converted__,
  because a conversion inside a reader is one nobody wrote down.
* "Spyderisk.Exchange.Values" — the priors, the populations and the
  correlation: what a modeller asserts, as data, and how it is resolved against
  a model.
* "Spyderisk.Exchange.Result" — the answers: what ran, the status, the warnings
  in stable spellings, and one value per class the network answered. Synthetic
  nodes have no name a caller could act on and are not written.
* "Spyderisk.Exchange.Priors" — the likelihoods, in a file of their own: the
  @default@\/@type@\/@class@ statements "Spyderisk.Exchange.Values" makes, its
  own header keyword, and nothing about a causal model at all.
* "Spyderisk.Exchange" — a model and its values joined, as the @ModelInput@ a
  solver takes.

=== The Turtle reader — @Spyderisk.Turtle.*@

A causal model written as Turtle, read straight into what the calculator takes.
This is a component of its own, the only one that depends on a Turtle library
(@rdf4h@), and the calculator does not depend on it: it is an input to the
calculator and no part of it.

* "Spyderisk.Turtle.Graph" — a Turtle file as a set of triples, and the lookups
  the readers make.  The one module that touches the parser.
* "Spyderisk.Turtle.Causal" — a domain graph and a generated causal graph read
  as the declarations of a model, with the table of what each statement means.
* "Spyderisk.Turtle.Input" — those declarations, a priors file and, if there is
  one, an annotations file, as the @ModelInput@ a solver takes.
* "Spyderisk.Turtle.Populations" — the populations file: how many instances each
  asset class of the tangible model stands for, and how each relation is wired.
* "Spyderisk.Turtle.Annotate" — from those and the structural model, a
  population for every class and an arity for every edge of a causal model, under
  the names of whichever engine's file is being annotated.
* "Spyderisk.Turtle.Annotations" — the file that carries them to the calculator,
  next to the priors.
* "Spyderisk.Turtle.Model" — a tangible or structural model, read against a
  domain model: an asset class is a node typed by its most specific type, a
  relation class a node with two edges.
* "Spyderisk.Turtle.Domain" — a domain model's Turtle, as the tables both
  formats of a domain state.
* "Spyderisk.Turtle.Compare" — two models in Turtle, compared as models rather
  than as text.
* "Spyderisk.Turtle.Write" — a generated model written as Turtle in the shape the
  SPARQL pipeline writes, so the same readers read either.
* "Spyderisk.Turtle.Engine" — the Haskell generation steps on Turtle: tangible
  to structural, structural to causal, with each created class's cardinality
  carried through.

=== A domain as data — @Spyderisk.Domain.*@

A domain model is the types a domain names, its annotations and its generation
rules. Here it is stated as plain tables, which can be written in a file, built
into a 'Spyderisk.Model.Domain.DomainModel', read back off one, and compared.

* "Spyderisk.Domain.Source" — the tables, and their grammar. Imports nothing:
  it is all a domain file imports.
* "Spyderisk.Domain.Build" — the tables to a domain model and back, and as the
  text of a Haskell module.
* "Spyderisk.Domain.Compare" — a domain in two formats, compared by isomorphism
  and by name, with what only one states reported.
* "Spyderisk.Domain.Load" — a domain file read at run time with the GHC API,
  under Safe Haskell, in a component of its own.

=== The calculator's entry point

* "Spyderisk.Infer" — __the calculator, as one call__.  A solver, a model, a
  result; the whole outward-facing surface of the inference layer.
* "Spyderisk.Infer.Solver.Translate" — causal model to lifted causal network.
  With "Spyderisk.Infer" itself, one of the two modules of @Spyderisk.Infer.*@
  that read @Spyderisk.Model.*@.

== Tests

The test tree is documented here too: the laws stated in this documentation
are claims about the code, and the tests are where those claims are
checked.  Each specification module names the laws it checks.

=== The Math layer, directly

* "Test.Math.TypedGraphUnionSpec" — @Math.TypedGraph.Union@ against toy
  graphs, checked before it is used for anything Spyderisk-shaped: that a
  union glues elements and connectors correctly, refuses what it must, and
  that narrowing it back down along either embedding recovers the graph that
  went in.

=== Harness and fixtures

* "Test.Harness" — a zero-dependency runner.
* "Test.Build", "Test.Infer.Models", "Test.Infer.Shapes",
  "Test.Spyderisk.Shapes" — model construction, fixed and size-parametric.
* "Test.Oracle" — an exact ground-network oracle, used to measure the error an
  approximating carrier incurs.
* "Test.Infer.Nets" — a case study's causal model translated to a network, for
  the probability carrier and the ordinal one; shared by the specifications
  that solve a case study and by the benchmark.

=== Algebraic laws

* "Test.Infer.SemiringSpec" — the semiring laws and the idempotence marker.
* "Test.Infer.ValuationSpec" — V1–V5, against every carrier.
* "Test.Infer.LatticeSpec" — the lattice laws and monotonicity of combination,
  over both a carrier lattice and a value lattice.
* "Test.Infer.ApproxSpec" — where each carrier's approximation is, per site.
* "Test.Infer.FactoredSpec" — that a gate's deferred part is the valuation its
  table would have been, and that a width bounds what is built rather than only
  what is kept.
* "Test.Infer.FaithfulSpec" — every manufactured factor has unit mass.
* "Test.Infer.SemiringValuationSpec" — the metric laws and the full algebra: that
  `vOne` is combination's identity, that `vPlus` is what marginalisation folds,
  that vacuous extension is a semiring homomorphism, that V5 is Frobenius
  reciprocity, and that annihilation moves the domain.
* "Test.Infer.TabularModelSpec" — the state abstraction: that a carrier's indexing
  and an instance's state space agree, and what each instance's states are.
* "Test.Infer.MultisetSpec" — the exact ordinal population, and the spread
  models measured against it.
* "Test.Infer.ExactWiringSpec" — the other half of that carrier's exactness:
  which parent instances a child sees, checked against the probability
  carrier's own occupancy arithmetic and on hand-built networks.
* "Test.Infer.EnumerateSpec" — three exact solvers against each other.
* "Test.Infer.EliminateSpec" — elimination against the junction tree, and the
  effect of a width bound.
* "Test.Infer.InferSpec" — that the boundary changes no answer: each solver
  constant against the call it names, and the reporting the facade adds on top
  of them.
* "Test.Infer.PolicySpec" — that the elimination order and the choice of DAG
  solver leave the answer alone, that the width does not, and that declining
  to condense is a policy.
* "Test.Infer.ScheduleSpec" — schedule invariance per carrier: that it holds
  at the two canonical points, width 1 and exactness, and fails at every width
  between them; and the two measurements that go with it, a summary's
  completion and whether the retraction is non-expansive.
* "Test.Infer.LawSpec" — L1 and L2 of the derivation, stated over the model
  boundary and run against every carrier: that a child's answer depends on its
  parents' dispersion and on the coupling between them, that a carrier keeping
  only a marginal is blind to both, that the two-moment carrier obeys L2, and
  that the copula carrier obeys L1.
* "Test.Infer.BetaSpec" — the copula carrier site by site: that its corner is
  the rate carrier exactly, that the two moments round-trip, that its two
  closed forms agree with the reference operation by operation, that it carries
  a population no other summary can, and the error a two-parent gate incurs.
* "Test.Infer.CopulaSpec" — the completion on its own: margins preserved,
  \(R = I\) the product and \(R = 1\) the copy, both exactly, and the moment
  monotone in \(r\) so that a correlation can be chosen by inverting it.
* "Test.Infer.GaussianSpec" — the numerics against closed forms: the
  classical reduction formulas for the orthant probabilities, and the
  measurement of what the quadrature budget buys.
* "Test.Infer.ConcSpec" — the mean-and-concentration frame between the exact
  frame and the level frame: that it is a coarsening of the multiset frame,
  and that its size is constant in the population.
* "Test.Infer.TripleSpec" — the value architecture: that a lattice and a gate
  evaluator solve a model, that cycles are free, and where propagating a
  triple compounds.
* "Test.Infer.TripleFacSpec" — that "Spyderisk.Likelihood.Impl.Carrier.TripleFac"
  run through the generic Kleene solver agrees, class for class and triple
  for triple, with "Spyderisk.Likelihood.Impl.Value.Triple" run through the bespoke
  sweep.
* "Test.Infer.PerClassSpec" — the total carrier and the two gate evaluators on
  it: that totalising changed no answer the partial carrier gave, that the
  shapes it refused now have principled ones, which of V1--V5 survive (all but
  V5, and V5 under a stated condition), and exactly where reading a parent's
  spread once per class parts company with recomputing it once per edge.

=== Algorithms

* "Test.Infer.NetworkSpec", "Test.Infer.CondenseSpec",
  "Test.Infer.JoinTreeSpec", "Test.Infer.JoinGraphSpec",
  "Test.Infer.HuginSpec", "Test.Infer.IdempotentSpec",
  "Test.Infer.LazySpec", "Test.Infer.BinaryTreeSpec",
  "Test.Infer.UnrollSpec",
  "Test.Infer.PolaritySpec", "Test.Infer.GuardSpec",
  "Test.Infer.SolveSpec", "Test.Infer.ArchitectureSpec".

=== Values and populations

* "Test.Infer.OrdinalSpec", "Test.Infer.LevelFrameSpec",
  "Test.Infer.PopulationSpec", "Test.Infer.PopClassSpec",
  "Test.Infer.PairwiseSpec", "Test.Infer.WiringSpec",
  "Test.Infer.InvarianceSpec".
* "Test.Infer.ArityInvarianceSpec" — that a calculator cannot separate the
  four arities at a singleton population, which is what lets the generator
  derive the wiring a model declares rather than the degree it currently has.
* "Test.Infer.GoldenSpec" — the population arithmetic against the Java
  Spyderisk's own lookup tables.

=== Modelling and the pipeline

* "Test.Spyderisk.AmalgamationSpec", "Test.Spyderisk.ArrowSubtypingSpec",
  "Test.Spyderisk.GenerateSpec", "Test.Spyderisk.GroundingSpec",
  "Test.Spyderisk.ArityConstraintSpec", "Test.Spyderisk.StructuralSpec",
  "Test.Infer.TranslateSpec".
* "Test.Spyderisk.CoreSpec" — that @anchoredCore@, rebuilt as a
  @Math.TypedGraph.Union@ of its structural and causal halves, is exactly the
  nine-node, nine-edge schema it always was, and that the two halves and their
  embeddings are what they claim.
* "Test.Spyderisk.ExchangeSpec" — that declarations denote the model they were
  read from and nothing else: the round trip, the network it lifts to, and that
  dropping the domain's @undermines@ arrows changes the network; that priors
  resolve class, then type, then default; and that the priors and result files
  say what they mean.
* "Test.Turtle.CausalSpec" — that a causal model read from Turtle declares what
  the mapping defines, with its populations and correlations; that the answers
  it solves to are the committed ones; and that a core predicate the reading
  does not name is reported by name.
* "Test.Turtle.ModelSpec" — that a tangible model, and the structural model the
  SPARQL pipeline writes, read as the same model, with populations returned and
  a relation to a stranger refused.
* "Test.Turtle.DomainSpec" — that the Turtle and the Haskell statements of the
  bundled domain differ in exactly the known ways, and are isomorphic without
  them.
* "Test.Turtle.CompareSpec" — that a model is the same as itself and a changed
  one is not.
* "Test.Turtle.CorpusSpec" — that the Haskell engine and the SPARQL pipeline,
  run on the same small models, write structural models that are the same model
  and causal models that differ in exactly the known ways, and that every rule
  of the bundled domain fires somewhere in the corpus.
* "Test.Turtle.StructuralSpec" — a structural rule run end to end: the classes
  it derives are typed, linked, counted, and read back.
* "Test.Loader.LoadSpec" — that the bundled domain file reads as the bundled
  domain, and that a file reaching for an unsafe module or a splice is refused.
* "Test.Math.IsomorphismSpec" — the laws of isomorphism, including the graph
  refinement alone cannot tell apart.
* "Test.Spyderisk.DomainBuildSpec" — that a domain's tables round trip and the
  rebuilt domain generates the same models.
* "Test.Turtle.AnnotateSpec" — that the populations and arities of a causal
  model follow from the tangible model's, on either engine's file: the same
  values under different threat names, and the same answers once read.
* "Test.Turtle.BoundarySpec" — that the Turtle component is the only stanza of
  the package description that names a Turtle library.
* "Test.Spyderisk.GroundExpand" — computes the ground reading of a condensed
  structural model, over which "Test.Spyderisk.GroundExpandSpec" fires the
  real domain rules.
* "Test.Spyderisk.Spaces.Domain", "Test.Spyderisk.Spaces.TangibleModel",
  "Test.Spyderisk.Spaces.Rules.AssetProperty",
  "Test.Spyderisk.Spaces.Rules.ThreatRules", "Test.Spyderisk.Pipeline" — the
  worked spaces example: a domain, an instance model, and the causal rules over
  them.
* "Test.Spyderisk.CaseStudy", "Test.Spyderisk.DemoPipeline" — end-to-end case
  studies.

== Entry points

Each program declares @module Main@, so none can appear in this tree; they are
listed here instead.  The programs are under @apps\/@, and the specification
suites under the @test\/@ directory of the module they test.

[@spyderisk-demo@ (@apps\/demo\/Main.hs@)]
    The case-study demo.  @spyderisk-demo [--case NAME] [--impl NAME]@ runs one
    case study through one implementation.

[@spyderisk-test@ (@modules\/core\/test\/Spec.hs@)]
    Every specification module of the core, run by "Test.Harness".

[@spyderisk-examples@ (@apps\/examples\/Examples.hs@)]
    Worked examples, formatted for a terminal.

[@spyderisk-bench@ (@apps\/bench\/Bench.hs@)]
    Timing and allocation measurements over "Test.Infer.Shapes" and
    "Test.Spyderisk.Shapes".

[@spyderisk-run@ (@apps\/run\/Run.hs@)]
    Runs a model through a chosen likelihood implementation and algorithm.

[@spyderisk-generate@ (@apps\/generate\/Main.hs@)]
    The generation engine's command line: tangible to structural to causal
    model, with the domain read from a domain file.

[@spyderisk-compare@ (@apps\/compare\/Main.hs@)]
    Compares two statements of one thing: a domain in two formats, or two
    models.
