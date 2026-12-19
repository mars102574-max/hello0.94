import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0666
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2470445056,2472542208]. -/
theorem ok :
    finalOK (runWide bank 1178 ⟨2716270627350858634410,2716272089519142463018,23779865610377,23779873715164,p0666,true⟩)
      2718577593041717711830 2718579056104488687150 23780798583763 23780806692646 = true := by decide +kernel

end Psi094.Range32.Chunks.C0666
