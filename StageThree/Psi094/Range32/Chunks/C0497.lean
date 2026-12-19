import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0497
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2116026368,2118123520]. -/
theorem ok :
    finalOK (runWide bank 1009 ⟨2326607128991506701830,2326608443001371137276,23609597416561,23609604829124,p0497,true⟩)
      2328914111300152930109 2328915426145790631134 23610686579181 23610693995840 = true := by decide +kernel

end Psi094.Range32.Chunks.C0497
