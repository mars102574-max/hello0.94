import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0505
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2132803584,2134900736]. -/
theorem ok :
    finalOK (runWide bank 1017 ⟨2345034504953671916288,2345035825708384986517,23618280656674,23618288102005,p0505,true⟩)
      2347338225703778828269 2347339547311017539876 23619361255829 23619368705256 = true := by decide +kernel

end Psi094.Range32.Chunks.C0505
