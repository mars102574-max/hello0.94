import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0125
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1335885824,1337982976]. -/
theorem ok :
    finalOK (runWide bank 637 ⟨1468814687103163651307,1468815706415956044944,23103882870758,23103888759608,p0125,true⟩)
      1471128858415260427316 1471129878486967080585 23105607592970 23105613485916 = true := by decide +kernel

end Psi094.Range32.Chunks.C0125
