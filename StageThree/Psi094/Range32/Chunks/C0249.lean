import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0249
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1595932672,1598029824]. -/
theorem ok :
    finalOK (runWide bank 761 ⟨1754756105266948808949,1754757219401886253589,23299445810201,23299452206956,p0249,true⟩)
      1757060841427660629691 1757061956336278940160 23300889684848 23300896085699 = true := by decide +kernel

end Psi094.Range32.Chunks.C0249
