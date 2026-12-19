import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0860
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2877292544,2879389696]. -/
theorem ok :
    finalOK (runWide bank 1372 ⟨3163628404595805913862,3163630053583702592543,23947487313593,23947496213004,p0860,true⟩)
      3165933269022234928118 3165934919032893645482 23948288412722 23948297316229 = true := by decide +kernel

end Psi094.Range32.Chunks.C0860
