import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0380
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1870659584,1872756736]. -/
theorem ok :
    finalOK (runWide bank 892 ⟨2056803173816790907630,2056804391330347445177,23474084061111,23474090994442,p0380,true⟩)
      2059107450273502463251 2059108668591712715147 23475316005155 23475322942582 = true := by decide +kernel

end Psi094.Range32.Chunks.C0380
