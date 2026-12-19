import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0769
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2686451712,2688548864]. -/
theorem ok :
    finalOK (runWide bank 1281 ⟨2953786854398536395837,2953788413395746352834,23872029677996,23872038204671,p0769,true⟩)
      2956102256036053684357 2956103815973268253322 23872887663812 23872896194583 = true := by decide +kernel

end Psi094.Range32.Chunks.C0769
