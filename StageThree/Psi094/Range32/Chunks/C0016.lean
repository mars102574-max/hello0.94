import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0016
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1107296256,1109393408]. -/
theorem ok :
    finalOK (runWide bank 528 ⟨1217503092250893483644,1217504029435062128509,22897534032873,22897539475259,p0016,true⟩)
      1219814096385842263651 1219815034324515230396 22899614470101 22899619916583 = true := by decide +kernel

end Psi094.Range32.Chunks.C0016
