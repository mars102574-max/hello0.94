import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0596
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2323644416,2325741568]. -/
theorem ok :
    finalOK (runWide bank 1108 ⟨2554886268293102620147,2554887667638643007678,23712508032616,23712515850683,p0596,true⟩)
      2557192678011650815649 2557194078225607642092 23713499921968 23713507744131 = true := by decide +kernel

end Psi094.Range32.Chunks.C0596
