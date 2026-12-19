import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0695
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2531262464,2533359616]. -/
theorem ok :
    finalOK (runWide bank 1207 ⟨2783148943087570572122,2783150432063118343546,23806605512508,23806613736079,p0695,true⟩)
      2785460727732765238164 2785462217638708877232 23807516079003 23807524306670 = true := by decide +kernel

end Psi094.Range32.Chunks.C0695
