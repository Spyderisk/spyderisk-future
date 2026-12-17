module Domain where
import Spyderisk.Domain.Source
import System.IO.Unsafe (unsafePerformIO)

structuralTables :: StructuralSource
structuralTables = unsafePerformIO (return (StructuralSource [] [] [] [] [] []))
