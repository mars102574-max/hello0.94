import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0113
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1310720000,1312817152]. -/
theorem ok :
    finalOK (runWide bank 625 ⟨1441149977027938797940,1441150987259791085521,23082972379049,23082978218747,p0113,true⟩)
      1443456942357127395978 1443457953344440801078 23084730189563 23084736033357 = true := by decide +kernel

end Psi094.Range32.Chunks.C0113
