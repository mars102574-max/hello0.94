import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0491
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2103443456,2105540608]. -/
theorem ok :
    finalOK (runWide bank 1003 ⟨2312760125571307750237,2312761434541399311979,23603039685873,23603047073860,p0491,true⟩)
      2315071801924721729046 2315073111730387135477 23604135360702 23604142752785 = true := by decide +kernel

end Psi094.Range32.Chunks.C0491
