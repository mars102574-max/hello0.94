import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0490
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2101346304,2103443456]. -/
theorem ok :
    finalOK (runWide bank 1002 ⟨2310452120644248081553,2310453428766407938651,23601942918105,23601950301996,p0490,true⟩)
      2312760125571307750237 2312761434541399311979 23603039685873 23603047073860 = true := by decide +kernel

end Psi094.Range32.Chunks.C0490
