import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0417
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1948254208,1950351360]. -/
theorem ok :
    finalOK (runWide bank 929 ⟨2142112898843319578772,2142114146367110928989,23518771008501,23518778093384,p0417,true⟩)
      2144419603445761008818 2144420851782560826380 23519953913215 23519961002194 = true := by decide +kernel

end Psi094.Range32.Chunks.C0417
