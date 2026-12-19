import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0714
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2571108352,2573205504]. -/
theorem ok :
    finalOK (runWide bank 1226 ⟨2826984867770723739095,2826986374359644691826,23823778627852,23823786929247,p0714,true⟩)
      2829291124391545191717 2829292631918471235173 23824675088500 23824683393991 = true := by decide +kernel

end Psi094.Range32.Chunks.C0714
