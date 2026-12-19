import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0346
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1799356416,1801453568]. -/
theorem ok :
    finalOK (runWide bank 858 ⟨1978429516877694030215,1978430707159974150613,23431354867054,23431361661121,p0346,true⟩)
      1980734651071015104125 1980735842151147728683 23432635601103 23432642399266 = true := by decide +kernel

end Psi094.Range32.Chunks.C0346
