import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0923
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3009413120,3011510272]. -/
theorem ok :
    finalOK (runWide bank 1435 ⟨3308869462347582155421,3308871176432734921883,23996850095771,23996859253230,p0923,true⟩)
      3311180275908118362689 3311181991061153908532 23997616036818 23997625198373 = true := by decide +kernel

end Psi094.Range32.Chunks.C0923
