import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0622
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2378170368,2380267520]. -/
theorem ok :
    finalOK (runWide bank 1134 ⟨2614826061096212376541,2614827483484579855200,23738010728220,23738018652783,p0622,true⟩)
      2617128837568301515168 2617130260880055391319 23738979885796 23738987814455 = true := by decide +kernel

end Psi094.Range32.Chunks.C0622
