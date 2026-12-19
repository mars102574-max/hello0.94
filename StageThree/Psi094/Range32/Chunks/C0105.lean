import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0105
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1293942784,1296039936]. -/
theorem ok :
    finalOK (runWide bank 617 ⟨1422702065200595533098,1422703069394177665285,23068807799691,23068813606621,p0105,true⟩)
      1425002506164857262668 1425003511111173889519 23070588383527 23070594194553 = true := by decide +kernel

end Psi094.Range32.Chunks.C0105
