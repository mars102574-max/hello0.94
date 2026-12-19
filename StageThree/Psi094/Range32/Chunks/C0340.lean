import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0340
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1786773504,1788870656]. -/
theorem ok :
    finalOK (runWide bank 852 ⟨1964579868663791670124,1964581054160385350962,23423638975273,23423645744764,p0340,true⟩)
      1966883775706522057513 1966884961998871824274 23424928723314 23424935496901 = true := by decide +kernel

end Psi094.Range32.Chunks.C0340
