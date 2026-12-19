import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0415
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1944059904,1946157056]. -/
theorem ok :
    finalOK (runWide bank 927 ⟨2137497313899819807190,2137498559783121605847,23516401374328,23516408451019,p0415,true⟩)
      2139802026237114261186 2139803272935472358266 23517586829789 23517593910576 = true := by decide +kernel

end Psi094.Range32.Chunks.C0415
