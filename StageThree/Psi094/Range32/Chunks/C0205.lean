import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0205
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1503657984,1505755136]. -/
theorem ok :
    finalOK (runWide bank 717 ⟨1653295703380773352506,1653296783576329208360,23233961704132,23233967920662,p0205,true⟩)
      1655609940322410242369 1655611021287338111174 23235494122225 23235500342851 = true := by decide +kernel

end Psi094.Range32.Chunks.C0205
