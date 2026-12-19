import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0006
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1086324736,1088421888]. -/
theorem ok :
    finalOK (runWide bank 518 ⟨1194437506393695820133,1194438436044659003588,22876510241687,22876515643113,p0006,true⟩)
      1196746905409871448661 1196747835815324086363 22878630803203 22878636208725 = true := by decide +kernel

end Psi094.Range32.Chunks.C0006
