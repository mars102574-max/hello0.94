import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0894
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2948595712,2950692864]. -/
theorem ok :
    finalOK (runWide bank 1406 ⟨3242027641841874205138,3242029325502286780921,23974402471540,23974411510215,p0894,true⟩)
      3244334424468982802131 3244336109175492308514 23975184205243 23975193248014 = true := by decide +kernel

end Psi094.Range32.Chunks.C0894
