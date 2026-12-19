import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0073
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1226833920,1228931072]. -/
theorem ok :
    finalOK (runWide bank 585 ⟨1348903501431755154047,1348904481510290413160,23010250981819,23010256657677,p0073,true⟩)
      1351206288515349504135 1351207269345616722410 23012128882276 23012134562230 = true := by decide +kernel

end Psi094.Range32.Chunks.C0073
