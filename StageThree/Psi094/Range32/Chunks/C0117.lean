import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0117
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1319108608,1321205760]. -/
theorem ok :
    finalOK (runWide bank 629 ⟨1450367382050895997073,1450368395301696895621,23089986822192,23089992678274,p0117,true⟩)
      1452674859479003296125 1452675873485735775546 23091733463106 23091739323284 = true := by decide +kernel

end Psi094.Range32.Chunks.C0117
