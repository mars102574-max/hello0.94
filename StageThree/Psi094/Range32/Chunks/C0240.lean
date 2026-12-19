import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0240
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1577058304,1579155456]. -/
theorem ok :
    finalOK (runWide bank 752 ⟨1733996503527743084295,1733997610698941468020,23286364897672,23286371257563,p0240,true⟩)
      1736305197724017242843 1736306305669070097498 23287826041295 23287832405282 = true := by decide +kernel

end Psi094.Range32.Chunks.C0240
