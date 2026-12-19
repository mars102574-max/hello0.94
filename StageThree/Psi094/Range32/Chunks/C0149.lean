import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0149
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1386217472,1388314624]. -/
theorem ok :
    finalOK (runWide bank 661 ⟨1524161448307417497380,1524162485797307604468,23144547355997,23144553343151,p0149,true⟩)
      1526460831763371890102 1526461870027978949149 23146209503051 23146215494301 = true := by decide +kernel

end Psi094.Range32.Chunks.C0149
