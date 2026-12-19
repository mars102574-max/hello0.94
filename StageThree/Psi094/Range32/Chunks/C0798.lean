import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0798
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2747269120,2749366272]. -/
theorem ok :
    finalOK (runWide bank 1310 ⟨3020649427765292750182,3020651014861524764020,23896643406000,23896652051459,p0798,true⟩)
      3022953666214370723359 3022955254259079104182 23897482405418 23897491054973 = true := by decide +kernel

end Psi094.Range32.Chunks.C0798
