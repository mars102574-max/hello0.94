import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0157
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1402994688,1405091840]. -/
theorem ok :
    finalOK (runWide bank 669 ⟨1542603894641155146347,1542604938220094667605,23157774704106,23157780724028,p0157,true⟩)
      1544905372580239368143 1544906416917245896925 23159416989744 23159423013762 = true := by decide +kernel

end Psi094.Range32.Chunks.C0157
