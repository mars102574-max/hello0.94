import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0663
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2464153600,2466250752]. -/
theorem ok :
    finalOK (runWide bank 1175 ⟨2709346897452951838108,2709348356899965552236,23777061930816,23777070023315,p0663,true⟩)
      2711658715354873153639 2711660175677706086723 23777997285253 23778005381848 = true := by decide +kernel

end Psi094.Range32.Chunks.C0663
