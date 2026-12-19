import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0439
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1994391552,1996488704]. -/
theorem ok :
    finalOK (runWide bank 951 ⟨2192849463321104440802,2192850729027670271133,23544505391132,23544512566127,p0439,true⟩)
      2195155452982807669525 2195156719503569770401 23545660945370 23545668124461 = true := by decide +kernel

end Psi094.Range32.Chunks.C0439
