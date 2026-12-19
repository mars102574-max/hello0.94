import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0081
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1243611136,1245708288]. -/
theorem ok :
    finalOK (runWide bank 593 ⟨1367342992861142788078,1367343978960233250073,23025185139066,23025190847692,p0081,true⟩)
      1369651337414197417432 1369652324267167556231 23027037726536 23027043439258 = true := by decide +kernel

end Psi094.Range32.Chunks.C0081
