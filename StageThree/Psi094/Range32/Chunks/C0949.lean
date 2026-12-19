import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0949
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3063939072,3066036224]. -/
theorem ok :
    finalOK (runWide bank 1461 ⟨3368830621625344960006,3368832363260394621371,24016593178343,24016602442298,p0949,true⟩)
      3371139493011398018830 3371141235607864114187 24017345493288 24017354761339 = true := by decide +kernel

end Psi094.Range32.Chunks.C0949
