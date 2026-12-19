import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0179
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1449132032,1451229184]. -/
theorem ok :
    finalOK (runWide bank 691 ⟨1593331189158223390607,1593332249476982311410,23193350189153,23193356299187,p0179,true⟩)
      1595636617541764698891 1595637678622757950081 23194940225474 23194946339604 = true := by decide +kernel

end Psi094.Range32.Chunks.C0179
