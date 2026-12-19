import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0136
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1358954496,1361051648]. -/
theorem ok :
    finalOK (runWide bank 648 ⟨1494193125258321934882,1494194152898650968793,23122707629050,23122713562956,p0136,true⟩)
      1496499526379315647833 1496500554777051112225 23124403096056 23124409034058 = true := by decide +kernel

end Psi094.Range32.Chunks.C0136
