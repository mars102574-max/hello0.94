import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0391
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1893728256,1895825408]. -/
theorem ok :
    finalOK (runWide bank 903 ⟨2082166569042547059249,2082167795422907292784,23487560117512,23487567095899,p0391,true⟩)
      2084468926214715275272 2084470153402189415148 23488777062749 23488784045232 = true := by decide +kernel

end Psi094.Range32.Chunks.C0391
