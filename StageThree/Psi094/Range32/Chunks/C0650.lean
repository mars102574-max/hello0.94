import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0650
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2436890624,2438987776]. -/
theorem ok :
    finalOK (runWide bank 1162 ⟨2679379284555457208120,2679380732152628556316,23764829354281,23764837393532,p0650,true⟩)
      2681687037938395261229 2681688486442315661159 23765775168633 23765783211980 = true := by decide +kernel

end Psi094.Range32.Chunks.C0650
