import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0509
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2141192192,2143289344]. -/
theorem ok :
    finalOK (runWide bank 1021 ⟨2354253126134484061256,2354254450279830747090,23622596695776,23622604157491,p0509,true⟩)
      2356561645786222733842 2356562970772840888110 23623673063504 23623680529315 = true := by decide +kernel

end Psi094.Range32.Chunks.C0509
