import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0127
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1340080128,1342177280]. -/
theorem ok :
    finalOK (runWide bank 639 ⟨1473425733668189287375,1473426754493235094935,23107329613961,23107335511003,p0127,true⟩)
      1475738975099924525822 1475739996683633574326 23109048942186 23109054843324 = true := by decide +kernel

end Psi094.Range32.Chunks.C0127
