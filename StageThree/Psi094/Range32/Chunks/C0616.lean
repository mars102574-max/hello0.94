import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0616
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2365587456,2367684608]. -/
theorem ok :
    finalOK (runWide bank 1128 ⟨2600985735282384605532,2600987152334375100720,23732177774451,23732185674438,p0616,true⟩)
      2603294377760806875988 2603295795704354865740 23733152084851 23733159988934 = true := by decide +kernel

end Psi094.Range32.Chunks.C0616
