import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0877
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2912944128,2915041280]. -/
theorem ok :
    finalOK (runWide bank 1389 ⟨3202822157600672555020,3202823823896514229620,23961027248707,23961036217750,p0877,true⟩)
      3205126347915925124600 3205128015197087122430 23961818546660 23961827519799 = true := by decide +kernel

end Psi094.Range32.Chunks.C0877
