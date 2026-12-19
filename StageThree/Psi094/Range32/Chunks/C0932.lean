import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0932
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3028287488,3030384640]. -/
theorem ok :
    finalOK (runWide bank 1444 ⟨3329616691594470678481,3329618415121702157721,24003724432061,24003733626384,p0932,true⟩)
      3331918453129883320826 3331920177618236418475 24004485600868 24004494799287 = true := by decide +kernel

end Psi094.Range32.Chunks.C0932
