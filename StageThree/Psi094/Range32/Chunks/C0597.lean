import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0597
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2325741568,2327838720]. -/
theorem ok :
    finalOK (runWide bank 1109 ⟨2557192678011650815649,2557194078225607642092,23713499921968,23713507744131,p0597,true⟩)
      2559500832309225331566 2559502233406269375271 23714490917323 23714498743582 = true := by decide +kernel

end Psi094.Range32.Chunks.C0597
