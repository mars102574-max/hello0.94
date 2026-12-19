import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0472
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2063597568,2065694720]. -/
theorem ok :
    finalOK (runWide bank 984 ⟨2268941530286205684889,2268942823334222892454,23582011684247,23582018994410,p0472,true⟩)
      2271252798860274801072 2271254092750224940094 23583128504710 23583135818969 = true := by decide +kernel

end Psi094.Range32.Chunks.C0472
