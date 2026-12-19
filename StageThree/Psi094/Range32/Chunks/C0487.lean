import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0487
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2095054848,2097152000]. -/
theorem ok :
    finalOK (runWide bank 999 ⟨2303534095511789443658,2303535401115249071543,23598646035272,23598653406875,p0487,true⟩)
      2305842132161296079265 2305843438597804049065 23599746094999 23599753470698 = true := by decide +kernel

end Psi094.Range32.Chunks.C0487
