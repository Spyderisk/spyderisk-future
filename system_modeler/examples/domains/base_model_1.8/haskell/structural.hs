-- The structural part of a domain model, stated as tables.  Edit the tables, not the shape of this file.
module Domain where

import Spyderisk.Domain.Source

structuralTables :: StructuralSource
structuralTables = StructuralSource
  { structuralNodes =
      [ ("spaces:Asset","AssetTypeNode")
      , ("spaces:Boundary","AssetTypeNode")
      , ("spaces:Entrance","AssetTypeNode")
      , ("spaces:PrivateSpace","AssetTypeNode")
      , ("spaces:PublicSpace","AssetTypeNode")
      , ("spaces:Space","AssetTypeNode")
      , ("spaces:World","AssetTypeNode")
      , ("spaces:from","AssetRelationTypeNode")
      , ("spaces:to","AssetRelationTypeNode")
      , ("spaces:with","AssetRelationTypeNode")
      ]
  , structuralEdges =
      [ ("from:src","spaces:from","spaces:Entrance","AssetRelationSrcEdge")
      , ("from:tgt","spaces:from","spaces:Space","AssetRelationTrgEdge")
      , ("to:src","spaces:to","spaces:Entrance","AssetRelationSrcEdge")
      , ("to:tgt","spaces:to","spaces:Space","AssetRelationTrgEdge")
      , ("with:src","spaces:with","spaces:Boundary","AssetRelationSrcEdge")
      , ("with:tgt","spaces:with","spaces:Space","AssetRelationTrgEdge")
      ]
  , structuralIsa =
      [ ("spaces:Boundary","spaces:Asset")
      , ("spaces:Entrance","spaces:Boundary")
      , ("spaces:PrivateSpace","spaces:Space")
      , ("spaces:PublicSpace","spaces:Space")
      , ("spaces:Space","spaces:Asset")
      , ("spaces:World","spaces:PublicSpace")
      , ("spaces:from","spaces:with")
      , ("spaces:to","spaces:with")
      ]
  , structuralEdgeIsa =
      [ ("from:src","with:src")
      , ("from:tgt","with:tgt")
      , ("to:src","with:src")
      , ("to:tgt","with:tgt")
      ]
  , arities =
      [ ("spaces:from","ManyToOne")
      , ("spaces:to","ManyToOne")
      , ("spaces:with","AnyAny")
      ]
  , structuralRules =
      []
  }
