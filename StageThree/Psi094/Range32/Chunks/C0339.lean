import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0339
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1784676352,1786773504]. -/
theorem ok :
    finalOK (runWide bank 851 ⟨1962273340283916621401,1962274524987681617666,23422347712554,23422354477949,p0339,true⟩)
      1964579868663791670124 1964581054160385350962 23423638975273 23423645744764 = true := by decide +kernel

end Psi094.Range32.Chunks.C0339
