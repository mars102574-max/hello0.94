import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0461
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2040528896,2042626048]. -/
theorem ok :
    finalOK (runWide bank 973 ⟨2243586315586760264697,2243587599481864920194,23569651200063,23569658465170,p0461,true⟩)
      2245886356132028674235 2245887640860894376318 23570780640006 23570787909209 = true := by decide +kernel

end Psi094.Range32.Chunks.C0461
