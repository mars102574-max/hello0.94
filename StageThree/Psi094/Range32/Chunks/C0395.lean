import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0395
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1902116864,1904214016]. -/
theorem ok :
    finalOK (runWide bank 907 ⟨2091391334980912926532,2091392564606665743297,23492419837710,23492426832481,p0395,true⟩)
      2093699595166193420831 2093700825602285715898 23493631418984 23493638417851 = true := by decide +kernel

end Psi094.Range32.Chunks.C0395
