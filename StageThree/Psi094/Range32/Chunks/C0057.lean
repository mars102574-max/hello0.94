import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0057
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1193279488,1195376640]. -/
theorem ok :
    finalOK (runWide bank 569 ⟨1312020558574090189779,1312021526615331123748,22979760002182,22979765612504,p0057,true⟩)
      1314325314681865654449 1314326283475062050846 22981690662079 22981696276497 = true := by decide +kernel

end Psi094.Range32.Chunks.C0057
