import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0657
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2451570688,2453667840]. -/
theorem ok :
    finalOK (runWide bank 1169 ⟨2695515242969412790222,2695516696935101485767,23771433032421,23771441100344,p0657,true⟩)
      2697826644400791110218 2697828099296832299691 23772373185613 23772381257632 = true := by decide +kernel

end Psi094.Range32.Chunks.C0657
