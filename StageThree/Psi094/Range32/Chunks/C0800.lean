import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0800
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2751463424,2753560576]. -/
theorem ok :
    finalOK (runWide bank 1312 ⟨3025261862980549494716,3025263452082306492016,23898320765110,23898329418761,p0800,true⟩)
      3027565641725721265537 3027567231776552152164 23899158486049 23899167143796 = true := by decide +kernel

end Psi094.Range32.Chunks.C0800
