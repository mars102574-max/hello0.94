import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0862
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2881486848,2883584000]. -/
theorem ok :
    finalOK (runWide bank 1374 ⟨3168241786917448056457,3168243437868241873933,23949088928599,23949097836202,p0862,true⟩)
      3170548374155410578974 3170550026176594371630 23949888862062 23949897773761 = true := by decide +kernel

end Psi094.Range32.Chunks.C0862
