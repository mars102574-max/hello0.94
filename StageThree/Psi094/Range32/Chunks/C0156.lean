import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0156
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1400897536,1402994688]. -/
theorem ok :
    finalOK (runWide bank 668 ⟨1540300403167328809543,1540301445987658892628,23156129961787,23156135977613,p0156,true⟩)
      1542603894641155146347 1542604938220094667605 23157774704106 23157780724028 = true := by decide +kernel

end Psi094.Range32.Chunks.C0156
