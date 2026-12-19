import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0754
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2654994432,2657091584]. -/
theorem ok :
    finalOK (runWide bank 1266 ⟨2919202244954684136945,2919203789434731660348,23859078894715,23859087359950,p0754,true⟩)
      2921516826383638640458 2921518371895288789233 23859947042261 23859955511592 = true := by decide +kernel

end Psi094.Range32.Chunks.C0754
