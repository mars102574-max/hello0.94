import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0944
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3053453312,3055550464]. -/
theorem ok :
    finalOK (runWide bank 1456 ⟨3357294895745526943496,3357296632018320883608,24012823862811,24012833106286,p0944,true⟩)
      3359599702754217900833 3359601440054471521571 24013578760385 24013588007956 = true := by decide +kernel

end Psi094.Range32.Chunks.C0944
