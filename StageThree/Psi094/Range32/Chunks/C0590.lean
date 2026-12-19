import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0590
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2311061504,2313158656]. -/
theorem ok :
    finalOK (runWide bank 1102 ⟨2541051950821973485463,2541053344886055388064,23706537831784,23706545625275,p0590,true⟩)
      2543359403944926148392 2543360798888793623684 23707535119190 23707542916777 = true := by decide +kernel

end Psi094.Range32.Chunks.C0590
