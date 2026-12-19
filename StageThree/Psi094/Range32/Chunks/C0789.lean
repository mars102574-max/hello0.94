import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0789
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2728394752,2730491904]. -/
theorem ok :
    finalOK (runWide bank 1301 ⟨2999903874249262189496,2999905452579013641917,23889063461565,23889072070160,p0789,true⟩)
      3002206808584081630251 3002208387926370205225 23889908262762 23889916875453 = true := by decide +kernel

end Psi094.Range32.Chunks.C0789
