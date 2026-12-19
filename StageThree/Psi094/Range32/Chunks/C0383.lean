import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0383
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1876951040,1879048192]. -/
theorem ok :
    finalOK (runWide bank 895 ⟨2063722786475759809131,2063724006409424949978,23477775759961,23477782705580,p0383,true⟩)
      2066030230822620533166 2066031451559904251722 23479003576876 23479010526591 = true := by decide +kernel

end Psi094.Range32.Chunks.C0383
