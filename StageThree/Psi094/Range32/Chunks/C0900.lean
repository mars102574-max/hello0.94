import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0900
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2961178624,2963275776]. -/
theorem ok :
    finalOK (runWide bank 1412 ⟨3255852764479327920464,3255854454472120974482,23979084558390,23979093621641,p0900,true⟩)
      3258158870403054778339 3258160561445553670735 23979862971442 23979872038789 = true := by decide +kernel

end Psi094.Range32.Chunks.C0900
