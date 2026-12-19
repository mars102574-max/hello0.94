import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0072
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1224736768,1226833920]. -/
theorem ok :
    finalOK (runWide bank 584 ⟨1346609392772807888170,1346610372102484060800,23008369868527,23008375540289,p0072,true⟩)
      1348903501431755154047 1348904481510290413160 23010250981819 23010256657677 = true := by decide +kernel

end Psi094.Range32.Chunks.C0072
