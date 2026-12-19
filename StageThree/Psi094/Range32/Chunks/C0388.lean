import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0388
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1887436800,1889533952]. -/
theorem ok :
    finalOK (runWide bank 900 ⟨2075242040393677938446,2075243264351012806646,23483901179299,23483908145398,p0388,true⟩)
      2077556439018127555010 2077557663785892448058 23485122178780 23485129148975 = true := by decide +kernel

end Psi094.Range32.Chunks.C0388
