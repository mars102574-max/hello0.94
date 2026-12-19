import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0116
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1317011456,1319108608]. -/
theorem ok :
    finalOK (runWide bank 628 ⟨1448060860591763808584,1448061873086934070695,23088237402206,23088243254192,p0116,true⟩)
      1450367382050895997073 1450368395301696895621 23089986822192 23089992678274 = true := by decide +kernel

end Psi094.Range32.Chunks.C0116
