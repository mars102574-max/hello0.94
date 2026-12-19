import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0573
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2275409920,2277507072]. -/
theorem ok :
    finalOK (runWide bank 1085 ⟨2501858408977007103033,2501859788158974207183,23689444064165,23689451788024,p0573,true⟩)
      2504167148582210498628 2504168528649193243041 23690456970129 23690464698084 = true := by decide +kernel

end Psi094.Range32.Chunks.C0573
