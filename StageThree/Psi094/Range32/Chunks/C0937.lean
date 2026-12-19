import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0937
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3038773248,3040870400]. -/
theorem ok :
    finalOK (runWide bank 1449 ⟨3341150550195289862754,3341152279041163782116,24007525017484,24007534232287,p0937,true⟩)
      3343458850158291320581 3343460580021147234312 24008283560650 24008292779549 = true := by decide +kernel

end Psi094.Range32.Chunks.C0937
