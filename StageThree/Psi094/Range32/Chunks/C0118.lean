import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0118
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1321205760,1323302912]. -/
theorem ok :
    finalOK (runWide bank 630 ⟨1452674859479003296125,1452675873485735775546,23091733463106,23091739323284,p0118,true⟩)
      1454977492243335469468 1454978507004491373803 23093477333764 23093483198038 = true := by decide +kernel

end Psi094.Range32.Chunks.C0118
