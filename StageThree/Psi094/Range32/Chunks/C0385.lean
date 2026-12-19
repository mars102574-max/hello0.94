import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0385
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1881145344,1883242496]. -/
theorem ok :
    finalOK (runWide bank 897 ⟨2068333510726218977314,2068334732262940966995,23480230024220,23480236978031,p0385,true⟩)
      2070638026351195382509 2070639248691046194479 23481455105049 23481462062956 = true := by decide +kernel

end Psi094.Range32.Chunks.C0385
