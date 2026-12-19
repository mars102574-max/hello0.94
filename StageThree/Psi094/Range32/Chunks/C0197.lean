import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0197
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1486880768,1488977920]. -/
theorem ok :
    finalOK (runWide bank 709 ⟨1634840833615590772179,1634841907681393274098,23221624858566,23221631042328,p0197,true⟩)
      1637153354887375885881 1637154429720671561578 23223174555572 23223180743430 = true := by decide +kernel

end Psi094.Range32.Chunks.C0197
