import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0368
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1845493760,1847590912]. -/
theorem ok :
    finalOK (runWide bank 880 ⟨2029149959276284243286,2029151167154596130096,23459192050648,23459198934827,p0368,true⟩)
      2031451238190787301948 2031452446871956412563 23460440784439 23460447672714 = true := by decide +kernel

end Psi094.Range32.Chunks.C0368
