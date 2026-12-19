import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0572
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2273312768,2275409920]. -/
theorem ok :
    finalOK (runWide bank 1084 ⟨2499546451757267342294,2499547830053500244368,23688430224218,23688437943981,p0572,true⟩)
      2501858408977007103033 2501859788158974207183 23689444064165 23689451788024 = true := by decide +kernel

end Psi094.Range32.Chunks.C0572
