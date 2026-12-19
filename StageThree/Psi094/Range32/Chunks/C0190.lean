import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0190
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1472200704,1474297856]. -/
theorem ok :
    finalOK (runWide bank 702 ⟨1618688387548957014622,1618689456260595758164,23210715387046,23210721542136,p0190,true⟩)
      1620992441855024626665 1620993511330260439493 23212280525917 23212286685103 = true := by decide +kernel

end Psi094.Range32.Chunks.C0190
