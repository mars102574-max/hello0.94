import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0957
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3080716288,3082813440]. -/
theorem ok :
    finalOK (runWide bank 1469 ⟨3387288541690409474901,3387290291658908513002,24022597333842,24022606630565,p0957,true⟩)
      3389591083407488414279 3389592834401067628488 24023345553147 24023354853966 = true := by decide +kernel

end Psi094.Range32.Chunks.C0957
