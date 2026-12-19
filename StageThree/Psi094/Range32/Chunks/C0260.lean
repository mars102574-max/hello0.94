import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0260
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1619001344,1621098496]. -/
theorem ok :
    finalOK (runWide bank 772 ⟨1780111610585080488846,1780112733245903249260,23315225094775,23315231536586,p0260,true⟩)
      1782418198002177253687 1782419321440202278944 23316648409340 23316654855247 = true := by decide +kernel

end Psi094.Range32.Chunks.C0260
