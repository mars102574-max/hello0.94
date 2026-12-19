import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0594
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2319450112,2321547264]. -/
theorem ok :
    finalOK (runWide bank 1106 ⟨2550269387599188015671,2550270785167102975902,23710521565445,23710529375320,p0594,true⟩)
      2552581567484880604070 2552582965936035002536 23711515247648 23711523061619 = true := by decide +kernel

end Psi094.Range32.Chunks.C0594
