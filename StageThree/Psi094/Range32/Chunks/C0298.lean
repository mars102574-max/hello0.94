import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0298
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1698693120,1700790272]. -/
theorem ok :
    finalOK (runWide bank 810 ⟨1867734373207655989739,1867735525526531184053,23368056231345,23368062828804,p0298,true⟩)
      1870036777837696186987 1870037930942182288913 23369412814140 23369419415695 = true := by decide +kernel

end Psi094.Range32.Chunks.C0298
