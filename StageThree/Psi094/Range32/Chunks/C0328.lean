import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0328
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1761607680,1763704832]. -/
theorem ok :
    finalOK (runWide bank 840 ⟨1936909634092815404816,1936910810066102176906,23408042825872,23408049546211,p0328,true⟩)
      1939215320494010921739 1939216497258691896488 23409350987975 23409357712410 = true := by decide +kernel

end Psi094.Range32.Chunks.C0328
