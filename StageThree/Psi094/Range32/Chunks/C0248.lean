import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0248
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1593835520,1595932672]. -/
theorem ok :
    finalOK (runWide bank 760 ⟨1752446992055083018659,1752448105415067332445,23298000036967,23298006429626,p0248,true⟩)
      1754756105266948808949 1754757219401886253589 23299445810201 23299452206956 = true := by decide +kernel

end Psi094.Range32.Chunks.C0248
