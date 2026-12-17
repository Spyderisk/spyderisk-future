# V1.5 Base Model — Changes from Spyderisk_pipeline

**Date:** (Updated) 2026-05-26  
**Author:** Betul Gokkaya  
**Purpose:** Documents what changed in each base model file and why, to support validation with Sandor (Step 6).

---

## Overview

The V1.5 base model consists of four files. Two required changes; two did not.

| File | Status | Reason |
|---|---|---|
| `core_model.ttl` | **Modified** | Missing new V1.5 properties used by all generation rules |
| `structural_model.ttl` | **Rewritten** | Was instance-based (V1.4); must be class-based (V1.5) |
| `domain_model.ttl` | **No change** | Already defines the class hierarchy generation rules expect |
| `domain_model_with_clasess.ttl` | **No change** | Exact duplicate of `domain_model.ttl` — can be removed |

---

## Step 1 — core_model.ttl: What Was Missing (and Updated Decision)

The generation rules INSERT and query properties that did not exist in the original core model.  
Without these definitions, Fuseki would accept the data but Sandor would have no schema to validate against.

### 1.1 Cause Properties (Meeting-Aligned)

The untyped `score:caused_by` is retained for backwards compatibility.
After supervisor discussion, the v1.5 baseline treats causes within a threat as necessary.
Sufficiency is represented at threat-combination level (for example, multiple threats inducing the same behaviour), not as mixed cause-role values on a single threat.

| Property | Status in v1.5 | Meaning | Note |
|---|---|---|---|
| `score:necessary_cause` | **Used by generation rules** | ALL listed causes on one threat must hold (AND) | `min(L(cause1), L(cause2), ...)` |
| `score:sufficient_cause` | **Defined for compatibility, not currently used by generation rules** | ANY ONE listed cause is enough (OR) | Reserved for future use if needed |

Both properties share the same domain (`score:Threat`) and range (`score:ThreatCause`) as `score:caused_by`.
No reified `score:cause_role` property is used in the current v1.5 baseline.

### 1.2 New Population Annotation Properties

Two new annotation properties allow Sandor to select the correct computation path for each entity.

| Property | Domain | Range class | Purpose |
|---|---|---|---|
| `score:population_correlation` | `score:CausalEntity` | `score:PopulationCorrelation` | Is likelihood shared across the population or per-individual? |
| `score:cardinality` | *(unrestricted)* | `score:Cardinality` | Does the class represent one individual or many? |

### 1.3 New Role Participation Properties (Meeting-Aligned)

To implement explicit role-driven determination in rules, two role-specific sub-properties of `score:involves` are added.

| Property | Domain | Range | Purpose |
|---|---|---|---|
| `score:involves_unique` | `score:Threat` | `score:Asset` | Marks assets bound to unique roles (distinct bindings map to distinct threat identities) |
| `score:involves_nonunique` | `score:Threat` | `score:Asset` | Marks assets bound to non-unique roles (multiple bindings can participate in one threat) |

### 1.4 New Named Individuals

Each annotation property has a fixed set of allowed values, defined as named individuals.

| Individual | Type | Meaning |
|---|---|---|
| `score:Correlated` | `score:PopulationCorrelation` | All members share the same likelihood — `L_I = L_U = L̄` |
| `score:Independent` | `score:PopulationCorrelation` | Each member has an independent likelihood — use `L_N` / `L_S` lookup tables |
| `score:Singleton` | `score:Cardinality` | Class represents exactly one individual — singleton row in lookup table |
| `score:NonSingleton` | `score:Cardinality` | Class represents multiple individuals — population-size-adjusted functions apply |

### 1.5 What Was NOT Changed in core_model.ttl

All existing classes and properties are preserved unchanged.

| Preserved | Reason |
|---|---|
| `score:caused_by` | Kept as the parent property; `necessary_cause` is actively used in rule output |
| `score:Threat`, `score:ThreatCause`, `score:CausalEntity`, etc. | Unchanged — domain model and generation rules reference these |
| `score:induces`, `score:triggered_by`, `score:has_control`, `score:undermines` | Reused as-is in V1.5 generation rules |
| `score:involves`, `score:links_from`, `score:links_to` | Reused as-is |
| `score:Likelihood`, `score:has_likelihood` | Unchanged — Sandor's responsibility |

---

## Step 2 — structural_model.ttl: Instance-Based → Class-Based

This file required a complete rewrite. The V1.4 model uses individual asset instances;  
the V1.5 model uses asset **classes** representing populations.

### 2.1 Asset Declaration Pattern Change

Every asset and boundary is now a class (`rdfs:subClassOf`) instead of an instance (`rdf:type`).  
A `score:cardinality` annotation is added to every class.

| Aspect | V1.4 (Spyderisk_pipeline) | V1.5 |
|---|---|---|
| Keyword | `rdf:type` (abbreviated `a`) | `rdfs:subClassOf` |
| Represents | A single named asset instance | A population of assets of this kind |
| Cardinality | Not declared | `score:cardinality score:Singleton` or `score:NonSingleton` |

**Example — Office space:**

```turtle
## V1.4 (instance)
test1:Office a spaces:PrivateSpace ;
    rdfs:label "Office" .

## V1.5 (class)
test1:Office rdfs:subClassOf spaces:PrivateSpace ;
    rdfs:label "Office" ;
    score:cardinality score:Singleton .
```

### 2.2 Asset Class Inventory

All six assets from V1.4 are preserved but declared as classes.  
All are Singleton because this test case models a single, known building.

| Class URI | Superclass | Cardinality | Description |
|---|---|---|---|
| `test1:World` | `spaces:World` | Singleton | Global public space |
| `test1:Street` | `spaces:PublicSpace` | Singleton | Street outside the building |
| `test1:Vestibule` | `spaces:PrivateSpace` | Singleton | Office building entry hall |
| `test1:Office` | `spaces:PrivateSpace` | Singleton | Room where people work |
| `test1:StrongRoom` | `spaces:PrivateSpace` | Singleton | Cash storage room (no boundary — triggers S.E.pBPS.9) |
| `test1:Barn` | `spaces:PrivateSpace` | Singleton | Agricultural storage building |
| `test1:World-Street` | `spaces:Boundary` | Singleton | End of street to the world |
| `test1:Street-Barn` | `spaces:Entrance` | Singleton | Entrance to the barn |
| `test1:Vestibule-Office` | `spaces:Entrance` | Singleton | Door from entry hall to office |
| `test1:Office-World` | `spaces:Entrance` | Singleton | Back door exit from office |

### 2.3 Relationship Declaration Pattern Change

Every asset relationship is now also a **class** (`rdfs:subClassOf`) instead of an instance (`rdf:type`).  
The `score:links_from` and `score:links_to` properties now point to **asset classes**, not asset instances.

| Aspect | V1.4 (Spyderisk_pipeline) | V1.5 |
|---|---|---|
| Declaration | `test1:X a spaces:from` | `test1:X rdfs:subClassOf spaces:from, spaces:with` |
| links_from target | Asset instance (`test1:Street-Barn`) | Asset class (`test1:Street-Barn`) |
| links_to target | Asset instance (`test1:Street`) | Asset class (`test1:Street`) |
| spaces:with superclass | Inferred via `rdf:type spaces:from` | Declared explicitly (see below) |

**Example — Entrance relationship:**

```turtle
## V1.4 (instance)
test1:Street-Barn-from-Street a spaces:from ;
    score:links_from test1:Street-Barn ;
    score:links_to   test1:Street .

## V1.5 (class — note both spaces:from AND spaces:with are declared)
test1:Street-Barn-from-Street rdfs:subClassOf spaces:from, spaces:with ;
    score:links_from test1:Street-Barn ;
    score:links_to   test1:Street .
```

### 2.4 Why Both spaces:from and spaces:with Are Declared

The generation rules match relationship classes with the pattern:

```sparql
?rel rdfs:subClassOf spaces:with ;
     score:links_from ?boundaryClass ;
     score:links_to   ?spaceClass .
```

In SPARQL, `?rel rdfs:subClassOf spaces:with` matches only if `rdfs:subClassOf spaces:with` is **directly stated** on `?rel`.  
It does NOT automatically follow the `spaces:from rdfs:subClassOf spaces:with` chain unless Fuseki has RDFS reasoning enabled.

To guarantee the rules work in both reasoning and non-reasoning Fuseki configurations, all directional relationship classes explicitly declare **both** their specific type **and** `spaces:with`.

| Relationship class | Superclasses declared | Direction |
|---|---|---|
| `test1:World-Street-with-World` | `spaces:with` | Boundary ↔ World |
| `test1:World-Street-with-Street` | `spaces:with` | Boundary ↔ Street |
| `test1:Street-Barn-from-Street` | `spaces:from`, `spaces:with` | Entrance → outside (Street) |
| `test1:Street-Barn-to-Barn` | `spaces:to`, `spaces:with` | Entrance → inside (Barn) |
| `test1:Vestibule-Office-from-Vestibule` | `spaces:from`, `spaces:with` | Entrance → outside (Vestibule) |
| `test1:Vestibule-Office-to-Office` | `spaces:to`, `spaces:with` | Entrance → inside (Office) |
| `test1:Office-World-from-World` | `spaces:from`, `spaces:with` | Entrance → outside (World) |
| `test1:Office-World-to-Office` | `spaces:to`, `spaces:with` | Entrance → inside (Office) |

### 2.5 TargetSystem Declaration

`test1:TestCase1` remains an instance of `score:TargetSystem`.  
Its `score:has_structure` properties now reference the new class URIs (same local names, now classes not instances).

---

## Step 3 — domain_model.ttl: No Changes Required

The domain model defines the class hierarchy that the generation rules reference:  
`spaces:PrivateSpace`, `spaces:Boundary`, `spaces:Entrance`, `spaces:with`, `spaces:Fire`, etc.

These definitions are already correct for V1.5 and required no changes.

| What the rules use | Where it is defined | Status |
|---|---|---|
| `spaces:PrivateSpace`, `spaces:PublicSpace`, `spaces:World` | domain_model.ttl | Unchanged |
| `spaces:Boundary`, `spaces:Entrance` | domain_model.ttl | Unchanged |
| `spaces:with`, `spaces:from`, `spaces:to` | domain_model.ttl | Unchanged |
| `spaces:Fire`, `spaces:OccupantTW`, `spaces:FireResistance`, etc. | domain_model.ttl | Unchanged |
| `spaces:S.F.S.1`, `spaces:S.P.SBPS.3`, etc. (9 threat classes) | domain_model.ttl | Unchanged |
| `spaces:SprinklerSystem`, `spaces:LockedDoor`, `spaces:FireEscape` | domain_model.ttl | Unchanged |

Note: the domain model uses `score:caused_by` in its threat class declarations.  
This is schema-level documentation (describing what *kinds* of things are causes) and is not used by the generation rules.  
The generation rules INSERT `score:necessary_cause` directly — these operate at a different level.

---

## Step 4 — domain_model_with_clasess.ttl: Duplicate

This file is byte-for-byte identical to `domain_model.ttl`.  
It appears to have been created as a copy. It can be safely deleted; only one copy is needed.

---

## Summary: Interface to Generation Rules

After applying these changes, the generation rules can find everything they need:

| What the rule needs | Where it finds it |
|---|---|
| Asset class hierarchy (`rdfs:subClassOf+ spaces:PrivateSpace`) | `structural_model.ttl` (rewritten) |
| Relationship classes (`rdfs:subClassOf spaces:with`) | `structural_model.ttl` (rewritten) |
| Cardinality annotations (`score:cardinality score:Singleton`) | `structural_model.ttl` (rewritten) |
| Domain property declarations (`score:has_asset_property`) | `domain_model.ttl` (unchanged) |
| Threat and control strategy class URIs | `domain_model.ttl` (unchanged) |
| `score:necessary_cause` property definition | `core_model.ttl` (extended) |
| `score:population_correlation` property definition | `core_model.ttl` (extended) |
| `score:cardinality` property definition | `core_model.ttl` (extended) |
| `score:Singleton`, `score:NonSingleton`, `score:Correlated`, `score:Independent` | `core_model.ttl` (extended) |
