import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0859
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2875195392,2877292544]. -/
theorem ok :
    finalOK (runWide bank 1371 ⟨3161323784987587527929,3161325432863215998039,23946685630357,23946694525672,p0859,true⟩)
      3163628404595805913862 3163630053583702592543 23947487313593 23947496213004 = true := by decide +kernel

end Psi094.Range32.Chunks.C0859
