import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0379
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1868562432,1870659584]. -/
theorem ok :
    finalOK (runWide bank 891 ⟨2054499100497139463526,2054500317209263912570,23472850735184,23472857664419,p0379,true⟩)
      2056803173816790907630 2056804391330347445177 23474084061111 23474090994442 = true := by decide +kernel

end Psi094.Range32.Chunks.C0379
