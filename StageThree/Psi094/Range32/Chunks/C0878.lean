import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0878
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2915041280,2917138432]. -/
theorem ok :
    finalOK (runWide bank 1390 ⟨3205126347915925124600,3205128015197087122430,23961818546660,23961827519799,p0878,true⟩)
      3207429595832465567376 3207431264147383875916 23962609275536 23962618252771 = true := by decide +kernel

end Psi094.Range32.Chunks.C0878
