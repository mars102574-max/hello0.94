import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0471
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2061500416,2063597568]. -/
theorem ok :
    finalOK (runWide bank 983 ⟨2266637421948032358976,2266638714169219359186,23580893728213,23580901034280,p0471,true⟩)
      2268941530286205684889 2268942823334222892454 23582011684247 23582018994410 = true := by decide +kernel

end Psi094.Range32.Chunks.C0471
