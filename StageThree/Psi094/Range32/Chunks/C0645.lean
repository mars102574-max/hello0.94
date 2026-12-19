import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0645
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2426404864,2428502016]. -/
theorem ok :
    finalOK (runWide bank 1157 ⟨2667854883779989334575,2667856326873488967977,23760088039801,23760096058572,p0645,true⟩)
      2670161618534703023987 2670163062549998298590 23761037939752 23761045962619 = true := by decide +kernel

end Psi094.Range32.Chunks.C0645
