import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0389
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1889533952,1891631104]. -/
theorem ok :
    finalOK (runWide bank 901 ⟨2077556439018127555010,2077557663785892448058,23485122178780,23485129148975,p0389,true⟩)
      2079857617937756328803 2079858843511657751725 23486341823850 23486348798141 = true := by decide +kernel

end Psi094.Range32.Chunks.C0389
