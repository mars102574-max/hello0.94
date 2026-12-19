import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0916
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2994733056,2996830208]. -/
theorem ok :
    finalOK (runWide bank 1428 ⟨3292749511311053820053,3292751218189006155706,23991473516167,23991482644954,p0916,true⟩)
      3295051350091179409736 3295053057972713375359 23992243210523 23992252343406 = true := by decide +kernel

end Psi094.Range32.Chunks.C0916
