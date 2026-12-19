import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0090
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1262485504,1264582656]. -/
theorem ok :
    finalOK (runWide bank 602 ⟨1388107112209342042588,1388108105091474873501,23041747114915,23041752860405,p0090,true⟩)
      1390410928694806501973 1390411922329791498444 23043572028793 23043577778379 = true := by decide +kernel

end Psi094.Range32.Chunks.C0090
