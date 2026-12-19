import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0489
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2099249152,2101346304]. -/
theorem ok :
    finalOK (runWide bank 1001 ⟨2308143361519429692908,2308144668786885793685,23600845055211,23600852435006,p0489,true⟩)
      2310452120644248081553 2310453428766407938651 23601942918105 23601950301996 = true := by decide +kernel

end Psi094.Range32.Chunks.C0489
