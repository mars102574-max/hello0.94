import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0271
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1642070016,1644167168]. -/
theorem ok :
    finalOK (runWide bank 783 ⟨1805489051268545474367,1805490182484262838226,23330781127384,23330787614251,p0271,true⟩)
      1807790830217865134746 1807791962211541577265 23332184459172 23332190950135 = true := by decide +kernel

end Psi094.Range32.Chunks.C0271
