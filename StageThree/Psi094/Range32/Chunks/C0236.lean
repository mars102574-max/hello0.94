import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0236
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1568669696,1570766848]. -/
theorem ok :
    finalOK (runWide bank 748 ⟨1724772296761239129029,1724773400843478910184,23280500828169,23280507171676,p0236,true⟩)
      1727078698851655514321 1727079803706731176170 23281969780195 23281976127798 = true := by decide +kernel

end Psi094.Range32.Chunks.C0236
