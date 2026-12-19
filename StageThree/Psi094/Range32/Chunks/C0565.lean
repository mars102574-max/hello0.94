import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0565
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2258632704,2260729856]. -/
theorem ok :
    finalOK (runWide bank 1077 ⟨2483377180713330105260,2483378552897840680115,23681307047526,23681314738617,p0565,true⟩)
      2485688229971851409694 2485689603038355943054 23682327473927 23682335169114 = true := by decide +kernel

end Psi094.Range32.Chunks.C0565
