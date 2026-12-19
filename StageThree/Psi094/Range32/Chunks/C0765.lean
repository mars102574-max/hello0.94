import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0765
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2678063104,2680160256]. -/
theorem ok :
    finalOK (runWide bank 1277 ⟨2944570933776231267171,2944572488910293735669,23868591023834,23868599534125,p0765,true⟩)
      2946878304261766652068 2946879860362082055706 23869451696104 23869460210491 = true := by decide +kernel

end Psi094.Range32.Chunks.C0765
