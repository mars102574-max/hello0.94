import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0242
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1581252608,1583349760]. -/
theorem ok :
    finalOK (runWide bank 754 ⟨1738613466154515415095,1738614574872913751251,23289285245772,23289291613855,p0242,true⟩)
      1740921029089468499252 1740922138581735242970 23290742516241 23290748888420 = true := by decide +kernel

end Psi094.Range32.Chunks.C0242
