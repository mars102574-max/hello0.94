import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0945
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3055550464,3057647616]. -/
theorem ok :
    finalOK (runWide bank 1457 ⟨3359599702754217900833,3359601440054471521571,24013578760385,24013588007956,p0945,true⟩)
      3361909713150289920398 3361911451472521723168 24014333140012 24014342391679 = true := by decide +kernel

end Psi094.Range32.Chunks.C0945
