import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0257
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1612709888,1614807040]. -/
theorem ok :
    finalOK (runWide bank 769 ⟨1773198546507690333492,1773199666841859499725,23310944062676,23310950492199,p0257,true⟩)
      1775500770828397639026 1775501891937679333903 23312372926243 23312379359862 = true := by decide +kernel

end Psi094.Range32.Chunks.C0257
