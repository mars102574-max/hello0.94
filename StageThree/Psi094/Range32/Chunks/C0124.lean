import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0124
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1333788672,1335885824]. -/
theorem ok :
    finalOK (runWide bank 636 ⟨1466504662615492474659,1466505681170825063422,23102155438840,23102161323594,p0124,true⟩)
      1468814687103163651307 1468815706415956044944 23103882870758 23103888759608 = true := by decide +kernel

end Psi094.Range32.Chunks.C0124
