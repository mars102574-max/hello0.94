import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0095
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1272971264,1275068416]. -/
theorem ok :
    finalOK (runWide bank 607 ⟨1399646394619035180849,1399647391272571494922,23050841545175,23050847311145,p0095,true⟩)
      1401948572464327988364 1401949569870434137102 23052651439144 23052657209210 = true := by decide +kernel

end Psi094.Range32.Chunks.C0095
