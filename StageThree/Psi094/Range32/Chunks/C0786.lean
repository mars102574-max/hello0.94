import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0786
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2722103296,2724200448]. -/
theorem ok :
    finalOK (runWide bank 1298 ⟨2993000827542094559209,2993002402943534767963,23886525156368,23886533752675,p0786,true⟩)
      2995299110157889640147 2995300686601651871172 23887371909368 23887380509771 = true := by decide +kernel

end Psi094.Range32.Chunks.C0786
