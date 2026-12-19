import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0231
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1558183936,1560281088]. -/
theorem ok :
    finalOK (runWide bank 743 ⟨1713254549242417924077,1713255649447188287623,23273126485036,23273132808063,p0231,true⟩)
      1715562699933429322087 1715563800909188679102 23274605315717 23274611642840 = true := by decide +kernel

end Psi094.Range32.Chunks.C0231
