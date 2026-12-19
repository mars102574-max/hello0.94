import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0089
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1260388352,1262485504]. -/
theorem ok :
    finalOK (runWide bank 601 ⟨1385800736369729753496,1385801728498209087474,23039919167090,23039924908484,p0089,true⟩)
      1388107112209342042588 1388108105091474873501 23041747114915 23041752860405 = true := by decide +kernel

end Psi094.Range32.Chunks.C0089
