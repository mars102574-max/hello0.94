import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0426
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1967128576,1969225728]. -/
theorem ok :
    finalOK (runWide bank 938 ⟨2162864388828050942726,2162865643707506961078,23529371613711,23529378735458,p0426,true⟩)
      2165169783446029034986 2165171039144162760190 23530543174608 23530550300451 = true := by decide +kernel

end Psi094.Range32.Chunks.C0426
