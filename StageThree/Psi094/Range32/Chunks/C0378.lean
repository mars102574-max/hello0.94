import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0378
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1866465280,1868562432]. -/
theorem ok :
    finalOK (runWide bank 890 ⟨2052193446593084255644,2052194662500644442177,23471616024272,23471622949411,p0378,true⟩)
      2054499100497139463526 2054500317209263912570 23472850735184 23472857664419 = true := by decide +kernel

end Psi094.Range32.Chunks.C0378
