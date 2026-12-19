import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0958
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3082813440,3084910592]. -/
theorem ok :
    finalOK (runWide bank 1470 ⟨3389591083407488414279,3389592834401067628488,24023345553147,24023354853966,p0958,true⟩)
      3391898705726826012811 3391900457812243435505 24024093263634 24024102568549 = true := by decide +kernel

end Psi094.Range32.Chunks.C0958
