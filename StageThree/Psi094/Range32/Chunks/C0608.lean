import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0608
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2348810240,2350907392]. -/
theorem ok :
    finalOK (runWide bank 1120 ⟨2582544526127039173640,2582545936038589579020,23724352052969,23724359920188,p0608,true⟩)
      2584851328119850302831 2584852738933266323014 23725333319647 23725341190962 = true := by decide +kernel

end Psi094.Range32.Chunks.C0608
