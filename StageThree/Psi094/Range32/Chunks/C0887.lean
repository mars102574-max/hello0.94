import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0887
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2933915648,2936012800]. -/
theorem ok :
    finalOK (runWide bank 1399 ⟨3225883086185242211918,3225884762664978013025,23968914717583,23968923727586,p0887,true⟩)
      3228187711021043954081 3228189388541156129964 23969700361367 23969709375466 = true := by decide +kernel

end Psi094.Range32.Chunks.C0887
