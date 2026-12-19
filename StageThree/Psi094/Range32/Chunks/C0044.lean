import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0044
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1166016512,1168113664]. -/
theorem ok :
    finalOK (runWide bank 556 ⟨1282052181168992334040,1282053139433614347030,22954347960180,22954353517254,p0044,true⟩)
      1284355312829758069686 1284356271845705159927 22956323720993 22956329282163 = true := by decide +kernel

end Psi094.Range32.Chunks.C0044
