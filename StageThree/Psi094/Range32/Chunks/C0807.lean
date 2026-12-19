import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0807
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2766143488,2768240640]. -/
theorem ok :
    finalOK (runWide bank 1319 ⟨3041392910581877068005,3041394506594199512285,23904171452182,23904180134505,p0807,true⟩)
      3043702201340397800491 3043703798307225005317 23905004728961 23905013415380 = true := by decide +kernel

end Psi094.Range32.Chunks.C0807
