import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0493
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2107637760,2109734912]. -/
theorem ok :
    finalOK (runWide bank 1005 ⟨2317375477312145436666,2317376787957884050211,23605229944752,23605237340931,p0493,true⟩)
      2319681336757393468766 2319682648230117264655 23606323440204 23606330840479 = true := by decide +kernel

end Psi094.Range32.Chunks.C0493
