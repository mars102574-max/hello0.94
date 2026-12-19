import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0710
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2562719744,2564816896]. -/
theorem ok :
    finalOK (runWide bank 1222 ⟨2817749331519158981560,2817750834430604157286,23820185458213,23820193743224,p0710,true⟩)
      2820058944533402626755 2820060448357757457656 23821084852077 23821093141184 = true := by decide +kernel

end Psi094.Range32.Chunks.C0710
