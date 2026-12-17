{-# LANGUAGE TemplateHaskell #-}
module Domain where
import Spyderisk.Domain.Source
import Language.Haskell.TH

structuralTables :: StructuralSource
structuralTables = $( [| StructuralSource [] [] [] [] [] [] |] )
