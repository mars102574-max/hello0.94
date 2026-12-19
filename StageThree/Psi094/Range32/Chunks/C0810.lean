import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0810
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2772434944,2774532096]. -/
theorem ok :
    finalOK (runWide bank 1322 ⟨3048320295094265659453,3048321894008287163431,23906669390358,23906678084969,p0810,true⟩)
      3050626300694475368808 3050627900600464069871 23907500776888 23907509475595 = true := by decide +kernel

end Psi094.Range32.Chunks.C0810
