import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0191
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1474297856,1476395008]. -/
theorem ok :
    finalOK (runWide bank 703 ⟨1620992441855024626665,1620993511330260439493,23212280525917,23212286685103,p0191,true⟩)
      1623305785856615563358 1623306856097966412694 23213843439998 23213849603280 = true := by decide +kernel

end Psi094.Range32.Chunks.C0191
