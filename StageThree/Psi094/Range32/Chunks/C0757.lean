import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0757
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2661285888,2663383040]. -/
theorem ok :
    finalOK (runWide bank 1269 ⟨2926120531786166639325,2926122079215175750623,23861681283635,23861689761158,p0757,true⟩)
      2928424454609550536775 2928426003028877130879 23862547379623 23862555861242 = true := by decide +kernel

end Psi094.Range32.Chunks.C0757
