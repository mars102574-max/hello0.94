import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0525
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2174746624,2176843776]. -/
theorem ok :
    finalOK (runWide bank 1037 ⟨2391153417286378590150,2391154755034505352782,23639693398522,23639700925773,p0525,true⟩)
      2393467121352549316907 2393468459965371476596 23640753166790 23640760698137 = true := by decide +kernel

end Psi094.Range32.Chunks.C0525
