import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0510
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2143289344,2145386496]. -/
theorem ok :
    finalOK (runWide bank 1022 ⟨2356561645786222733842,2356562970772840888110,23623673063504,23623680529315,p0510,true⟩)
      2358869577605918557121 2358870903448698201936 23624748378559 23624755848466 = true := by decide +kernel

end Psi094.Range32.Chunks.C0510
