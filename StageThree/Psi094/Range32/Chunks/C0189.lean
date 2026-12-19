import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0189
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1470103552,1472200704]. -/
theorem ok :
    finalOK (runWide bank 701 ⟨1616382794139923366927,1616383862088064451286,23209148017030,23209154168024,p0189,true⟩)
      1618688387548957014622 1618689456260595758164 23210715387046 23210721542136 = true := by decide +kernel

end Psi094.Range32.Chunks.C0189
