import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0056
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1191182336,1193279488]. -/
theorem ok :
    finalOK (runWide bank 568 ⟨1309714648150202785955,1309715615439127524637,22977825946206,22977831552432,p0056,true⟩)
      1312020558574090189779 1312021526615331123748 22979760002182 22979765612504 = true := by decide +kernel

end Psi094.Range32.Chunks.C0056
