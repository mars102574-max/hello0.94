import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0753
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2652897280,2654994432]. -/
theorem ok :
    finalOK (runWide bank 1265 ⟨2916892310706112110526,2916893854196270547603,23858210061154,23858218522293,p0753,true⟩)
      2919202244954684136945 2919203789434731660348 23859078894715 23859087359950 = true := by decide +kernel

end Psi094.Range32.Chunks.C0753
