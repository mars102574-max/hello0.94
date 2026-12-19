import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0603
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2338324480,2340421632]. -/
theorem ok :
    finalOK (runWide bank 1115 ⟨2571020561225684560296,2571021966725026132244,23719432540300,23719440387039,p0603,true⟩)
      2573326505477444090564 2573327911847511922624 23720418205316 23720426056151 = true := by decide +kernel

end Psi094.Range32.Chunks.C0603
