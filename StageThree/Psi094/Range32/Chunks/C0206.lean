import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0206
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1505755136,1507852288]. -/
theorem ok :
    finalOK (runWide bank 718 ⟨1655609940322410242369,1655611021287338111174,23235494122225,23235500342851,p0206,true⟩)
      1657915110791844420316 1657916192545877913735 23237024407511 23237030632233 = true := by decide +kernel

end Psi094.Range32.Chunks.C0206
