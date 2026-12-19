import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0306
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1715470336,1717567488]. -/
theorem ok :
    finalOK (runWide bank 818 ⟨1886182723702059957753,1886183882307666998988,23378862315419,23378868945646,p0306,true⟩)
      1888493615187795453583 1888494774579965017286 23380205638969 23380212273292 = true := by decide +kernel

end Psi094.Range32.Chunks.C0306
