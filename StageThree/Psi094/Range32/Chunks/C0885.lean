import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0885
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2929721344,2931818496]. -/
theorem ok :
    finalOK (runWide bank 1397 ⟨3221272768920749528518,3221274443321254401441,23967341743878,23967350745689,p0885,true⟩)
      3223577242621495038988 3223578918060985360497 23968128512022 23968137517929 = true := by decide +kernel

end Psi094.Range32.Chunks.C0885
