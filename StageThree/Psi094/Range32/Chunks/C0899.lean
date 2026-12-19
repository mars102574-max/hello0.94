import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0899
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2959081472,2961178624]. -/
theorem ok :
    finalOK (runWide bank 1411 ⟨3253547644663143338231,3253549333502677683608,23978305593856,23978314653011,p0899,true⟩)
      3255852764479327920464 3255854454472120974482 23979084558390 23979093621641 = true := by decide +kernel

end Psi094.Range32.Chunks.C0899
