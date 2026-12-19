import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0280
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1660944384,1663041536]. -/
theorem ok :
    finalOK (runWide bank 792 ⟨1826222440319029624839,1826223578542100361715,23343347096075,23343353619806,p0280,true⟩)
      1828531014222677178549 1828532153228006453236 23344734490940 23344741018767 = true := by decide +kernel

end Psi094.Range32.Chunks.C0280
