import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0504
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2130706432,2132803584]. -/
theorem ok :
    finalOK (runWide bank 1016 ⟨2342736451599854840981,2342737771512137674250,23617198994458,23617206435693,p0504,true⟩)
      2345034504953671916288 2345035825708384986517 23618280656674 23618288102005 = true := by decide +kernel

end Psi094.Range32.Chunks.C0504
