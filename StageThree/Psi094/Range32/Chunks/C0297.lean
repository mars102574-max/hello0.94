import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0297
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1696595968,1698693120]. -/
theorem ok :
    finalOK (runWide bank 809 ⟨1865431265035650501982,1865432416569927906776,23366697972727,23366704566090,p0297,true⟩)
      1867734373207655989739 1867735525526531184053 23368056231345 23368062828804 = true := by decide +kernel

end Psi094.Range32.Chunks.C0297
