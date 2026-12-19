import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0756
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2659188736,2661285888]. -/
theorem ok :
    finalOK (runWide bank 1268 ⟨2923822097078691323088,2923823643550067640216,23860814504875,23860822978302,p0756,true⟩)
      2926120531786166639325 2926122079215175750623 23861681283635 23861689761158 = true := by decide +kernel

end Psi094.Range32.Chunks.C0756
