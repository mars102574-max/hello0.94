import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0094
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1270874112,1272971264]. -/
theorem ok :
    finalOK (runWide bank 606 ⟨1397339372758529814331,1397340368657945344229,23049028667037,23049034428911,p0094,true⟩)
      1399646394619035180849 1399647391272571494922 23050841545175 23050847311145 = true := by decide +kernel

end Psi094.Range32.Chunks.C0094
