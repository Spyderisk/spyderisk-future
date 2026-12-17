## Generation Rule — T, the worker owns the laptop — CLASS-BASED
##
## Pattern: P in ?workerClass and R in ?roomClass cause Q in ?laptopClass,
## where ?workerClass is joined to ?laptopClass, and ?laptopClass to ?roomClass.
## Roles: worker (unique), room (unique), laptop (unique).
##
PREFIX rdfs:  <http://www.w3.org/2000/01/rdf-schema#>
PREFIX score: <http://ontology.spyderisk.org/ns/core#>
PREFIX dom:   <http://example.org/domain#>

INSERT {
  GRAPH <urn:spyderisk:causal_model> {
    ?threatClass rdfs:subClassOf dom:T ;
                 rdfs:label ?threatLabel ;
                 score:population_correlation score:Independent ;
                 score:cardinality ?threatCardinality ;
                 score:has_role ?workerRole, ?roomRole, ?laptopRole .

    ?workerRole a score:ThreatRole ;
                score:role_name "worker" ;
                score:role_uniqueness score:UniqueRole ;
                score:role_fulfilled_by ?workerClass ;
                score:role_has_cause ?pClass .

    ?roomRole a score:ThreatRole ;
              score:role_name "room" ;
              score:role_uniqueness score:UniqueRole ;
              score:role_fulfilled_by ?roomClass ;
              score:role_has_cause ?rClass .

    ?laptopRole a score:ThreatRole ;
                score:role_name "laptop" ;
                score:role_uniqueness score:UniqueRole ;
                score:role_fulfilled_by ?laptopClass ;
                score:role_has_effect ?qClass .
  }
}
WHERE {
  GRAPH <urn:spyderisk:structural> {
    ?workerRel rdfs:subClassOf dom:owns ;           # <-- Rule 1: dom:worksIn
               score:links_from ?workerClass ;
               score:links_to   ?laptopClass .      # <-- Rule 1: ?roomClass
    ?laptopRel rdfs:subClassOf dom:keptIn ;
               score:links_from ?laptopClass ;
               score:links_to   ?roomClass .
    ?workerClass rdfs:subClassOf+ dom:Worker .
    ?roomClass   rdfs:subClassOf+ dom:Room .
    ?laptopClass rdfs:subClassOf+ dom:Laptop .

    OPTIONAL { ?workerClass score:cardinality score:Singleton . BIND(true AS ?workerSing) }
    OPTIONAL { ?roomClass   score:cardinality score:Singleton . BIND(true AS ?roomSing) }
    OPTIONAL { ?laptopClass score:cardinality score:Singleton . BIND(true AS ?laptopSing) }
  }

  GRAPH <urn:spyderisk:causal_model> {
    ?workerClass score:has_asset_property ?pClass .
    ?pClass rdfs:subClassOf dom:P .

    ?roomClass score:has_asset_property ?rClass .
    ?rClass rdfs:subClassOf dom:R .

    ?laptopClass score:has_asset_property ?qClass .
    ?qClass rdfs:subClassOf dom:Q .
  }

  BIND(IF(BOUND(?workerSing) && BOUND(?roomSing) && BOUND(?laptopSing),
          score:Singleton, score:NonSingleton) AS ?threatCardinality)
  BIND(REPLACE(STR(?workerClass), ".*[/#]", "") AS ?workerName)
  BIND(REPLACE(STR(?roomClass),   ".*[/#]", "") AS ?roomName)
  BIND(REPLACE(STR(?laptopClass), ".*[/#]", "") AS ?laptopName)
  BIND(CONCAT(?workerName, "-", ?roomName, "-", ?laptopName) AS ?key)
  BIND(IRI(CONCAT("urn:threatclass:T:", ?key)) AS ?threatClass)
  BIND(CONCAT("T threat class for ", ?key) AS ?threatLabel)
  BIND(IRI(CONCAT("urn:role:T:", ?key, ":worker")) AS ?workerRole)
  BIND(IRI(CONCAT("urn:role:T:", ?key, ":room")) AS ?roomRole)
  BIND(IRI(CONCAT("urn:role:T:", ?key, ":laptop")) AS ?laptopRole)
}
