import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0837
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2829058048,2831155200]. -/
theorem ok :
    finalOK (runWide bank 1349 ⟨3110588469865878537876,3110590095666852439596,23928899074884,23928907880087,p0837,true⟩)
      3112896176145989303170 3112897802997586680759 23929713827476 23929722636775 = true := by decide +kernel

end Psi094.Range32.Chunks.C0837
