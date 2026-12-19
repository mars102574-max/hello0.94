import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0258
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1614807040,1616904192]. -/
theorem ok :
    finalOK (runWide bank 770 ⟨1775500770828397639026,1775501891937679333903,23312372926243,23312379359862,p0258,true⟩)
      1777807833729857891395 1777808955615360219786 23313799935339 23313806373054 = true := by decide +kernel

end Psi094.Range32.Chunks.C0258
