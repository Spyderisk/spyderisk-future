# V1.5 Generation Rules — Changes from Spyderisk_pipeline

**Date:** (Updated) 2026-05-26  
**Author:** Betul Gokkaya  
**Purpose:** Documents what changed in the generation rules and why, to support validation with Sandor (Step 6).

---

## Overview

The Spyderisk_pipeline rules generate causal entities from **individual asset instances**.  
The V1.5 rules generate causal entities from **asset classes representing populations**.

This is the single most important structural change. Everything else follows from it.

### Meeting-aligned semantic update

Following discussion with Mike, v1.5 rules use necessary-cause links for causes within each threat.
Sufficiency is represented at graph level (multiple threats converging on one behaviour via `score:induces`), not by mixing necessary and sufficient causes inside a single generated threat.

---

## 1. Structural Model Representation

| Aspect | Spyderisk_pipeline | V1.5 |
|---|---|---|
| Assets | Individual instances (`test1:Office a spaces:PrivateSpace`) | Classes (`test1:OfficeClass rdfs:subClassOf spaces:PrivateSpace`) |
| Asset relationships | Relationship instances (`test1:Vestibule-Office a spaces:with`) | Relationship classes (`test1:VestibuleOfficeRel rdfs:subClassOf spaces:with`) |
| Relationship links | `score:links_from ?door` on instances | `score:links_from ?doorClass` on classes |
| Population size | Not represented | `score:cardinality score:Singleton` or `score:cardinality score:NonSingleton` on each class |

---
## 2. WHERE Clause — How Rules Match the Structural Model

| Pattern | Spyderisk_pipeline | V1.5 |
|---|---|---|
| Find a space | `?space a spaces:PrivateSpace` | `?spaceClass rdfs:subClassOf+ spaces:PrivateSpace` |
| Find a boundary | `?door a spaces:Boundary` | `?doorClass rdfs:subClassOf+ spaces:Boundary` |
| Find a relationship | `?rel a spaces:with ;` `score:links_from ?door ;` `score:links_to ?space` | `?relClass rdfs:subClassOf spaces:with ;` `score:links_from ?doorClass ;` `score:links_to ?spaceClass` |
| Find a property | `?space score:has_asset_property ?fireProp .` `?fireProp a spaces:Fire` | `?spaceClass score:has_asset_property ?fireClass .` `?fireClass rdfs:subClassOf spaces:Fire` |

---

## 3. INSERT Clause — What Is Generated

| Aspect | Spyderisk_pipeline | V1.5 |
|---|---|---|
| Threat type declaration | `?threat a spaces:S.F.S.1` | `?threatClass rdfs:subClassOf spaces:S.F.S.1` |
| Threat URI prefix | `urn:threat:S.F.S.1:OfficeName` | `urn:threatclass:S.F.S.1:OfficeClassName` |
| Control strategy type | `?sprinklerSystem a spaces:SprinklerSystem` | `?sprinklerClass rdfs:subClassOf spaces:SprinklerSystem` |
| Cardinality annotation | Not generated | `score:cardinality score:Singleton` or `score:NonSingleton` |
| Population correlation | Not generated | `score:population_correlation score:Independent` on threat classes |

---

## 4. Cause Typing — Current v1.5 Rule Policy

The untyped `score:caused_by` is specialized in the core model.
Current generation rules use:
- `score:necessary_cause` for mandatory threat causes
- `score:caused_by` for optional blocking control strategies
- `score:triggered_by` for trigger-gated threats

| Property | Rule usage status | Meaning | Likelihood implication |
|---|---|---|---|
| `score:necessary_cause` | **Used** | All listed mandatory causes on one threat must hold (AND) | `min(L(cause1), L(cause2), ...)` |
| `score:caused_by` | **Used** | Optional blocker control strategy associated with a threat | Treated as blocker semantics (not mandatory cause conjunction) |
| `score:sufficient_cause` | **Not used in current generated graph** | Any one listed cause is enough (OR) | Reserved for future extension only |

**Finding in this domain:** mandatory threat causes are represented via `score:necessary_cause`; optional blocking controls are represented via `score:caused_by`.
The sufficient case already exists implicitly: multiple threats inducing the same `AssetBehaviour` via `score:induces` means any one threat is sufficient (OR), which Sandor handles from the `score:induces` direction.

### 4.1 Role semantics implementation (unique / non-unique)

Generation rules now emit explicit role participation predicates:

- `score:involves_unique` for unique roles
- `score:involves_nonunique` for non-unique roles

This keeps role semantics binary and machine-readable in the generated causal model while preserving `score:involves` for compatibility.
In some concrete structural models, a declared non-unique role can still behave like unique due to relationship/cardinality constraints (pseudo-unique runtime outcome).

---

## 5. Population Correlation Annotations

Added to every generated entity so Sandor can select the correct likelihood computation method.

| Entity type | Annotation | Rationale | Likelihood implication |
|---|---|---|---|
| TW attributes | `score:Correlated` | Same external context applies uniformly to all members | `L_I(R) = L_U(R) = L̄(R)` |
| Control properties | `score:Correlated` | Policy is applied to all members or none | `L_I(R) = L_U(R) = L̄(R)` |
| Threat classes | `score:Independent` | Each threat involves a distinct asset combination | Apply `L_N` / `L_S` lookup tables |
| Asset behaviour classes | `score:Independent` | Each behaviour depends on its own upstream causes | Apply `L_N` / `L_S` lookup tables |

---

## 6. Cardinality Derivation for Threat Classes

Threat class cardinality is derived from the cardinalities of all involved asset classes.

| Condition | Threat class cardinality | Implication for Sandor |
|---|---|---|
| All involved asset classes are `score:Singleton` | `score:Singleton` | `L_I = L_U = L̄` (singleton row in lookup table) |
| Any involved asset class is `score:NonSingleton` | `score:NonSingleton` | Use population-size-adjusted `L_N` / `L_S` functions |

---

## 7. Rule-by-Rule Summary

| Rule file | Threat class generated | Involved asset classes | Cause type | Control strategy class |
|---|---|---|---|---|
| `S.P.SBPS.3.ttl` | Physical intrusion | outside, door, inside | necessary + optional blocker | LockedDoor (blocks via `caused_by`) |
| `S.F.S.1.ttl` | Arson attack | space | necessary + optional blocker | SprinklerSystem (blocks via `caused_by`) |
| `S.F.SBS.0.ttl` | Spread of fire | outside, boundary, inside | All necessary | None |
| `E.D.BnS.0.ttl` | Dangerous movement | boundary, all adjacent spaces | All necessary (per space) | None |
| `E.D.SPES.6.ttl` | Blocked exit | inside, door, outside | triggered_by + necessary + optional blocker | FireEscape (blocks via `caused_by`) |
| `S.D.nBPS.0.ttl` | No way out | space, all boundaries | All necessary | None |
| `B.IS.BnUS.8.ttl` | Accessible boundary | boundary, public space | optional blocker link | FireEscape (blocks via `caused_by`) |
| `S.IS.BPSoB.8.ttl` | Accessible private space | private space, boundary | necessary + optional blocker | FireEscape (blocks via `caused_by`) |
| `S.E.pBPS.9.ttl` | Isolated space (error) | space | None (diagnostic only) | None |

---

## 8. Asset Property Inference — Changes

| Aspect | Spyderisk_pipeline | V1.5 |
|---|---|---|
| Matches | `?assetInstance a ?assetSubClass` (instances) | `?assetClass rdfs:subClassOf+ ?assetParentClass` (classes) |
| Generates | Individual property instance | Property **class** (`a rdfs:Class ; rdfs:subClassOf ?domainPropertyClass`) |
| Correlation annotation | Not generated | `score:population_correlation score:Correlated` |
| Cardinality | Not tracked | Inherited from asset class (`score:cardinality`) |

---

## 9. What Has NOT Changed

- The structural patterns used to identify which threats apply (the logical conditions remain identical).
- The domain model classes (`spaces:S.F.S.1`, `spaces:LockedDoor`, etc.) — unchanged.
- The core model properties (`score:involves`, `score:induces`, `score:triggered_by`, `score:has_control`, `score:undermines`) — reused as-is.
- The use of `OPTIONAL` blocks for control strategies that may or may not be present.
- The subquery pattern in `E.D.BnS.0` and `S.D.nBPS.0` for counting all-adjacent / all-boundary constraints.

---

## 10. Interface to Sandor — What the Rules Provide

The rules generate a causal model graph that Sandor can read directly. For each threat class in the graph, Sandor can find:

| Information | RDF property | Used for |
|---|---|---|
| What type of threat | `rdfs:subClassOf spaces:S.F.S.1` etc. | Identifying the threat pattern |
| What asset classes are involved | `score:involves ?assetClass` | Tracing the structural context |
| What effect is induced | `score:induces ?behaviourClass` | Identifying downstream effects |
| Which causes are necessary | `score:necessary_cause ?causeClass` | Apply `min` operator |
| Whether threat is triggered | `score:triggered_by ?csClass` | Boolean check before likelihood |
| Population correlation | `score:population_correlation` | Correlated vs independent computation |
| Population size | `score:cardinality` | Select correct row in `L_N` / `L_S` lookup table |
