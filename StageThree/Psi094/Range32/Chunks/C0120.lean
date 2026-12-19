import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0120
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1325400064,1327497216]. -/
theorem ok :
    finalOK (runWide bank 632 ⟨1457281707697525820505,1457282723213708438576,23095218442939,23095224311309,p0120,true⟩)
      1459587563259562530242 1459588579531357925209 23096956799363 23096962671829 = true := by decide +kernel

end Psi094.Range32.Chunks.C0120
