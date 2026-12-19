import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0880
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2919235584,2921332736]. -/
theorem ok :
    finalOK (runWide bank 1392 ⟨3209736282534543077865,3209737951891923240601,23963399436153,23963408417484,p0880,true⟩)
      3212044594984099468303 3212046265378758829231 23964189029330 23964198014757 = true := by decide +kernel

end Psi094.Range32.Chunks.C0880
