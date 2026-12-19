import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0256
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1610612736,1612709888]. -/
theorem ok :
    finalOK (runWide bank 768 ⟨1770892092507542963924,1770893212066082617495,23309513339816,23309519765243,p0256,true⟩)
      1773198546507690333492 1773199666841859499725 23310944062676 23310950492199 = true := by decide +kernel

end Psi094.Range32.Chunks.C0256
