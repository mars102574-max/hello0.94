import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0176
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1442840576,1444937728]. -/
theorem ok :
    finalOK (runWide bank 688 ⟨1586407087636043335140,1586408145665999944586,23188566237005,23188572334751,p0176,true⟩)
      1588712632093248956792 1588713690885586631779 23190163201613 23190169303455 = true := by decide +kernel

end Psi094.Range32.Chunks.C0176
