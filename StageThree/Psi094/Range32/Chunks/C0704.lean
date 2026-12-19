import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0704
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2550136832,2552233984]. -/
theorem ok :
    finalOK (runWide bank 1216 ⟨2803914272904473067197,2803915770208945678991,23814773590284,23814781850719,p0704,true⟩)
      2806219634339936604858 2806221132576893567538 23815677420138 23815685684669 = true := by decide +kernel

end Psi094.Range32.Chunks.C0704
