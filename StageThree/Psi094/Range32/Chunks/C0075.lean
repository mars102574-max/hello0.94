import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0075
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1231028224,1233125376]. -/
theorem ok :
    finalOK (runWide bank 587 ⟨1353520712509028441068,1353521694094866257742,23014003580835,23014009264885,p0075,true⟩)
      1355822137190890808610 1355823119528093672374 23015875088408 23015880776554 = true := by decide +kernel

end Psi094.Range32.Chunks.C0075
