import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0938
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3040870400,3042967552]. -/
theorem ok :
    finalOK (runWide bank 1450 ⟨3343458850158291320581,3343460580021147234312,24008283560650,24008292779549,p0938,true⟩)
      3345768363421336568416 3345770094362172292986 24009041580875 24009050803870 = true := by decide +kernel

end Psi094.Range32.Chunks.C0938
