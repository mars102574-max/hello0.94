import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0384
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1879048192,1881145344]. -/
theorem ok :
    finalOK (runWide bank 896 ⟨2066030230822620533166,2066031451559904251722,23479003576876,23479010526591,p0384,true⟩)
      2068333510726218977314 2068334732262940966995 23480230024220 23480236978031 = true := by decide +kernel

end Psi094.Range32.Chunks.C0384
