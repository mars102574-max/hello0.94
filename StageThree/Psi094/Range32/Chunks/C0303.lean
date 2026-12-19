import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0303
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1709178880,1711276032]. -/
theorem ok :
    finalOK (runWide bank 815 ⟨1879264137202149047723,1879265293447607876274,23374822469360,23374829087299,p0303,true⟩)
      1881577259318019447549 1881578416351433183106 23376170734641 23376177356676 = true := by decide +kernel

end Psi094.Range32.Chunks.C0303
