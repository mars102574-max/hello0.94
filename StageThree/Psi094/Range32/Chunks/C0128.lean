import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0128
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1342177280,1344274432]. -/
theorem ok :
    finalOK (runWide bank 640 ⟨1475738975099924525822,1475739996683633574326,23109048942186,23109054843324,p0128,true⟩)
      1478047019334378164775 1478048041675230812556 23110765586055 23110771491289 = true := by decide +kernel

end Psi094.Range32.Chunks.C0128
