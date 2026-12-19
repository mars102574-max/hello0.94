import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0611
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2355101696,2357198848]. -/
theorem ok :
    finalOK (runWide bank 1123 ⟨2589463474200435313281,2589464886803869055302,23727293229660,23727301109167,p0611,true⟩)
      2591767074054148145611 2591768487559763748187 23728271876124 23728279759727 = true := by decide +kernel

end Psi094.Range32.Chunks.C0611
