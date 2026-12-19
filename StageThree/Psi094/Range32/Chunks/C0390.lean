import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0390
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1891631104,1893728256]. -/
theorem ok :
    finalOK (runWide bank 902 ⟨2079857617937756328803,2079858843511657751725,23486341823850,23486348798141,p0390,true⟩)
      2082166569042547059249 2082167795422907292784 23487560117512 23487567095899 = true := by decide +kernel

end Psi094.Range32.Chunks.C0390
