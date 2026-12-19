import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0799
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2749366272,2751463424]. -/
theorem ok :
    finalOK (runWide bank 1311 ⟨3022953666214370723359,3022955254259079104182,23897482405418,23897491054973,p0799,true⟩)
      3025261862980549494716 3025263452082306492016 23898320765110 23898329418761 = true := by decide +kernel

end Psi094.Range32.Chunks.C0799
