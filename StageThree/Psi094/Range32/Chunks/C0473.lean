import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0473
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2065694720,2067791872]. -/
theorem ok :
    finalOK (runWide bank 985 ⟨2271252798860274801072,2271254092750224940094,23583128504710,23583135818969,p0473,true⟩)
      2273554590136275271058 2273555884846644373708 23584244191917 23584251510272 = true := by decide +kernel

end Psi094.Range32.Chunks.C0473
