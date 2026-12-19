import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0082
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1245708288,1247805440]. -/
theorem ok :
    finalOK (runWide bank 594 ⟨1369651337414197417432,1369652324267167556231,23027037726536,23027043439258,p0082,true⟩)
      1371960086111390691266 1371961073718413401315 23028887197788 23028892914606 = true := by decide +kernel

end Psi094.Range32.Chunks.C0082
