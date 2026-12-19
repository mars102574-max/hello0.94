import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0107
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1298137088,1300234240]. -/
theorem ok :
    finalOK (runWide bank 619 ⟨1427305616361213138796,1427306622061210820081,23072366088491,23072371903613,p0107,true⟩)
      1429609984441424977761 1429610990895521898584 23074140923863 23074146743081 = true := by decide +kernel

end Psi094.Range32.Chunks.C0107
