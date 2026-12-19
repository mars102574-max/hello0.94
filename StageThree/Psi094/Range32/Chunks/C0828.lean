import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0828
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2810183680,2812280832]. -/
theorem ok :
    finalOK (runWide bank 1340 ⟨3089830312732106365934,3089831929523229064614,23921539004816,23921547773155,p0828,true⟩)
      3092132644834427506720 3092134262586811914982 23922359227596 23922368000031 = true := by decide +kernel

end Psi094.Range32.Chunks.C0828
