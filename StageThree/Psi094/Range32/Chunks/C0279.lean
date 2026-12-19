import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0279
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1658847232,1660944384]. -/
theorem ok :
    finalOK (runWide bank 791 ⟨1823921321651100926016,1823922459095608405961,23341957948347,23341964467982,p0279,true⟩)
      1826222440319029624839 1826223578542100361715 23343347096075 23343353619806 = true := by decide +kernel

end Psi094.Range32.Chunks.C0279
