import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0019
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1113587712,1115684864]. -/
theorem ok :
    finalOK (runWide bank 531 ⟨1224421446733155741611,1224422386175915574049,22903763572162,22903769026836,p0019,true⟩)
      1226728761468269927150 1226729701664211230269 22905832266534 22905837725304 = true := by decide +kernel

end Psi094.Range32.Chunks.C0019
