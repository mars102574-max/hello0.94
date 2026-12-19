import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0386
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1883242496,1885339648]. -/
theorem ok :
    finalOK (runWide bank 898 ⟨2070638026351195382509,2070639248691046194479,23481455105049,23481462062956,p0386,true⟩)
      2072937883470073751005 2072939106620814029120 23482678822393 23482685784396 = true := by decide +kernel

end Psi094.Range32.Chunks.C0386
