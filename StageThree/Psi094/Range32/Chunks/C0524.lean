import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0524
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2172649472,2174746624]. -/
theorem ok :
    finalOK (runWide bank 1036 ⟨2388845998712847008096,2388847335607744093341,23638632607805,23638640130960,p0524,true⟩)
      2391153417286378590150 2391154755034505352782 23639693398522 23639700925773 = true := by decide +kernel

end Psi094.Range32.Chunks.C0524
