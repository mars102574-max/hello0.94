import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0422
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1958739968,1960837120]. -/
theorem ok :
    finalOK (runWide bank 934 ⟨2153646713003392708631,2153647964612855030244,23524672846718,23524679952081,p0422,true⟩)
      2155948424381225447097 2155949676823524726121 23525849422324 23525856531783 = true := by decide +kernel

end Psi094.Range32.Chunks.C0422
