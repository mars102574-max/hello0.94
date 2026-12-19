import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0766
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2680160256,2682257408]. -/
theorem ok :
    finalOK (runWide bank 1278 ⟨2946878304261766652068,2946879860362082055706,23869451696104,23869460210491,p0766,true⟩)
      2949185435628622809434 2949186992664455229590 23870311695188 23870320213671 = true := by decide +kernel

end Psi094.Range32.Chunks.C0766
