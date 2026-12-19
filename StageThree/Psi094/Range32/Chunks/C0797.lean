import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0797
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2745171968,2747269120]. -/
theorem ok :
    finalOK (runWide bank 1309 ⟨3018347289550922852411,3018348875735463019088,23895803765879,23895812407242,p0797,true⟩)
      3020649427765292750182 3020651014861524764020 23896643406000 23896652051459 = true := by decide +kernel

end Psi094.Range32.Chunks.C0797
