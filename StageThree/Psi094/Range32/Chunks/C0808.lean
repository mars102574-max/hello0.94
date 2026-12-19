import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0808
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2768240640,2770337792]. -/
theorem ok :
    finalOK (runWide bank 1320 ⟨3043702201340397800491,3043703798307225005317,23905004728961,23905013415380,p0808,true⟩)
      3046005536350477270366 3046007134306987830719 23905837374709 23905846065224 = true := by decide +kernel

end Psi094.Range32.Chunks.C0808
