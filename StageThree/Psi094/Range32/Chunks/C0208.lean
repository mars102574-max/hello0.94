import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0208
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1509949440,1512046592]. -/
theorem ok :
    finalOK (runWide bank 720 ⟨1660218544727401521261,1660219627247549465967,23238552565919,23238558794737,p0208,true⟩)
      1662518504951796879597 1662519588237072568542 23240078603345 23240084836259 = true := by decide +kernel

end Psi094.Range32.Chunks.C0208
