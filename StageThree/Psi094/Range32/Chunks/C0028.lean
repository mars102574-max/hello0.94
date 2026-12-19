import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0028
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1132462080,1134559232]. -/
theorem ok :
    finalOK (runWide bank 540 ⟨1245166713554091182137,1245167659767495595658,22922243178793,22922248670331,p0028,true⟩)
      1247465285941656732068 1247466232905111702351 22924277426709 22924282922343 = true := by decide +kernel

end Psi094.Range32.Chunks.C0028
