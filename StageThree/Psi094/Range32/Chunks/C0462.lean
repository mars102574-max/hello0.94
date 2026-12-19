import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0462
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2042626048,2044723200]. -/
theorem ok :
    finalOK (runWide bank 974 ⟨2245886356132028674235,2245887640860894376318,23570780640006,23570787909209,p0462,true⟩)
      2248198528174638457043 2248199813730526801546 23571908920952 23571916194251 = true := by decide +kernel

end Psi094.Range32.Chunks.C0462
