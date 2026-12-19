import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0036
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1149239296,1151336448]. -/
theorem ok :
    finalOK (runWide bank 548 ⟨1263592980833163331699,1263593933058637772179,22938412744695,22938418269001,p0036,true⟩)
      1265897325264545774173 1265898278241799375074 22940417322535 22940422850937 = true := by decide +kernel

end Psi094.Range32.Chunks.C0036
